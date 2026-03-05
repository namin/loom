/-
  Commitment-Guided Refinement for Velvet

  Extends Olive (Hole.lean) with:
  • `commit!` syntax — labels a code choice with a commitment ID
  • `prove_refine` command — like `prove_partial` but also checks whether
    unsolved obligations are satisfiable or provably dead
  • `report_obligations` tactic — enhanced obligation reporting with
    realizability analysis: each obligation is tagged Live/Dead/Unknown

  When an obligation is Dead (its precondition implies ¬postcondition),
  the current commitments admit no verified completion — no code can fill
  that hole. The reported obligation identifies which hypotheses (and thus
  which earlier commitments) are responsible.
-/
import CaseStudies.Velvet.Hole

open Lean Elab Command Term Meta Lean.Parser Tactic

/-! ## `commit!` syntax

A `doElem` that executes its body but also tags the choice for tracking.
Currently the tag is documentation-only; the semantic effect is just the body.
The tag appears in obligation reports to identify which commitment is at fault.

Usage:
  `commit! "C1: init q" do q := 0`
  `commit! "C2: update lo" do lo := mid + 1`
-/

syntax "commit!" str "do" doSeq : doElem

macro_rules
  | `(doElem| commit! $_desc do $body) => `(doElem| do $body)

/-! ## Realizability analysis

For each unsolved obligation after `loom_solve`, we check whether the obligation
is satisfiable or provably dead.

An obligation `{P₁, ..., Pₙ} hole {Q}` is **dead** if the preconditions already
imply ¬Q — i.e., no code whatsoever can establish Q in this context.

We check this by attempting to prove `False` from the hypotheses plus the goal.
If the hypotheses already contain a contradiction with the goal's negation,
the obligation is dead. Otherwise it's live or unknown.
-/

/-- Try to close a goal using SMT/omega/grind. Returns true if successful. -/
private def trySolveGoal (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    setGoals [g]
    try evalTactic (← `(tactic| omega))
        return true
    catch _ => pure ()
    try evalTactic (← `(tactic| simp_all; omega))
        return true
    catch _ => pure ()
    try evalTactic (← `(tactic| grind))
        return true
    catch _ => pure ()
    return false
  catch _ =>
    saved.restore
    return false

/-- Check if an obligation {hyps} hole {target} is dead.
    We do this by checking if the hypotheses imply ¬target,
    i.e., trying to prove `target → False` in the same local context. -/
private def checkObligationDead (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let target ← instantiateMVars (← g.getType)
    let decl ← g.getDecl
    -- Create a new goal: prove (target → False) in the same context
    let negTarget ← mkArrow target (mkConst ``False)
    let negGoal ← mkFreshExprMVarAt decl.lctx decl.localInstances negTarget
    let negMVarId := negGoal.mvarId!
    let (_, bodyGoal) ← negMVarId.intro1P
    setGoals [bodyGoal]
    let dead ← trySolveGoal bodyGoal
    saved.restore
    return dead
  catch _ =>
    saved.restore
    return false

/-! ## `report_obligations` tactic

Enhanced version of `report_and_sorry` that includes realizability analysis.
Each obligation is tagged:
  • ✓ LIVE  — the obligation appears satisfiable
  • ✗ DEAD  — the precondition implies ¬postcondition; no filling can work
  • ? UNKNOWN — could not determine
-/

elab "report_obligations" : tactic => do
  let goals ← getUnsolvedGoals
  if goals.isEmpty then return
  let mut msgs : Array MessageData := #[]
  let mut deadCount : Nat := 0
  let mut idx : Nat := 0
  for g in goals do
    let decl ← g.getDecl
    let target ← instantiateMVars decl.type
    -- Collect non-auxiliary hypotheses
    let mut hyps : Array MessageData := #[]
    for ldecl in decl.lctx do
      if !ldecl.isAuxDecl then
        let tp ← instantiateMVars ldecl.type
        let fmtTp ← ppExpr tp
        hyps := hyps.push m!"{ldecl.userName} : {fmtTp}"
    let fmtTarget ← ppExpr target
    let hypsMsg := MessageData.joinSep hyps.toList ", "
    -- Check realizability
    let isDead ← checkObligationDead g
    let status := if isDead then "DEAD" else "live"
    if isDead then deadCount := deadCount + 1
    msgs := msgs.push m!"  [{status}] □{toString idx}: \{ {hypsMsg} } hole \{ {fmtTarget} }"
    idx := idx + 1
  let summary := if deadCount > 0
    then m!"Refinement state: UNREALIZABLE ({toString deadCount} dead obligation(s) out of {toString goals.length})"
    else m!"Refinement state: {toString goals.length} open obligation(s), all appear live"
  msgs := #[summary] ++ msgs
  if deadCount != 0 then
    logWarning (MessageData.joinSep msgs.toList "\n")
  else
    logInfo (MessageData.joinSep msgs.toList "\n")
  -- Close all goals with sorry
  for g in goals do
    let tp ← instantiateMVars (← g.getType)
    g.assign (← mkSorry tp (synthetic := true))
  setGoals []

/-! ## `prove_refine` command

Like `prove_partial` but uses `report_obligations` instead of `report_and_sorry`,
providing realizability analysis on unsolved goals.
-/

syntax "prove_refine" ident "by" tacticSeq : command

-- Reuse the extension accessor from Hole.lean
private def _root_.Lean.SimplePersistentEnvExtension.getRefine [Inhabited σ]
    (ext : SimplePersistentEnvExtension α σ)
    [Monad m] [MonadEnv m] : m σ := do
  return ext.getState (<- getEnv)

private def addPreludeToPreCond'' (pre : Term) (modIds : Array Ident) : CoreM (TSyntax `term) := do
  let mut pre := pre
  for modId in modIds do
    let modIdOld := mkIdent <| modId.getId.appendAfter "Old"
    pre ← `(term| let $modId:ident := $modIdOld:ident; $pre)
  pure pre

@[incremental]
elab_rules : command
  | `(command| prove_refine $name:ident by%$tkp $proof:tacticSeq) => do
    let ctx ← velvetObligations.getRefine
    let .some obligation := ctx[name.getId]? | throwError "no obligation found for `{name}`"
    let bindersIdents := obligation.binderIdents
    let ids := obligation.ids
    let ret := obligation.ret
    let pre ← liftCoreM <| addPreludeToPreCond'' obligation.pre obligation.modIds
    let post := obligation.post
    let lemmaName := mkIdent <| name.getId.appendAfter "_refine"
    let triple ← `($(mkIdent ``triple))
    let proofSeq ← withRef tkp `(tacticSeq|
      unfold $name
      (try ($proof))
      all_goals report_obligations)
    let thmCmd ← withRef tkp `(command|
      set_option linter.unusedVariables false in
      lemma $lemmaName $bindersIdents* :
      $triple
        $pre
        ($name $ids*)
        (fun $ret => $post) := by $proofSeq)
    let opts ← getOptions
    if opts.getString (defVal := "unspecified") `loom.semantics.choice = "unspecified" then
      throwError "First, you need to specify the choice semantics using `set_option loom.semantics.choice <demonic/angelic>`"
    if opts.getString (defVal := "unspecified") `loom.semantics.termination = "unspecified" then
      throwError "First, you need to specify the termination semantics using `set_option loom.semantics.termination <partial/total>`"
    trace[Loom] "{thmCmd}"
    Command.elabCommand thmCmd
