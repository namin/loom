/-
  Commitment-Guided Refinement for Velvet

  Extends Olive (Hole.lean) with:
  • `commit!` syntax — labels a code choice with a commitment ID
  • `prove_refine` command — like `prove_partial` but with realizability
    analysis: each unsolved obligation is checked for liveness/deadness,
    and dead obligations trigger conflict extraction
  • Conflict extraction — when an obligation is dead, identifies the
    minimal subset of hypotheses responsible for the contradiction
  • Nogood database — conflicts are accumulated across refinement attempts
    and reported as reusable pruning knowledge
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

/-! ## Nogood database

A nogood is a set of hypothesis names that jointly cause a contradiction.
The database accumulates nogoods across `prove_refine` invocations within
a section, providing reusable pruning knowledge.
-/

/-- A conflict: the method name, obligation index, and the hypothesis names
    that form the minimal conflicting set. -/
structure Conflict where
  methodName : Name
  oblIdx     : Nat
  hyps       : Array Name
  target     : MessageData
  deriving Inhabited

/-- Nogood database. Currently uses IO.Ref for cross-command persistence.
    TODO: proper environment extension for incremental builds. -/
initialize nogoodDB : IO.Ref (Array Conflict) ← IO.mkRef #[]

/-! ## Realizability analysis -/

/-- Try to close a goal using omega/grind. Returns true if successful. -/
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

/-- Try to prove (target → False) in a given local context.
    Returns true if the hypotheses contradict the target. -/
private def checkDeadInCtx (lctx : LocalContext) (linsts : LocalInstances)
    (target : Expr) : TacticM Bool := do
  let saved ← saveState
  try
    let negTarget ← mkArrow target (mkConst ``False)
    let negGoal ← mkFreshExprMVarAt lctx linsts negTarget
    let (_, bodyGoal) ← negGoal.mvarId!.intro1P
    setGoals [bodyGoal]
    let dead ← trySolveGoal bodyGoal
    saved.restore
    return dead
  catch _ =>
    saved.restore
    return false

/-- Check if an obligation is dead. -/
private def checkObligationDead (g : MVarId) : TacticM Bool := do
  let target ← instantiateMVars (← g.getType)
  let decl ← g.getDecl
  checkDeadInCtx decl.lctx decl.localInstances target

/-- Extract a minimal conflict from a dead obligation.
    Greedily removes hypotheses one at a time; if the obligation
    remains dead without a hypothesis, that hypothesis is not needed.
    The remaining hypotheses form an approximate minimal conflict.

    We only consider non-type, non-auxiliary hypotheses (the semantic
    ones like invariants, branch conditions, requires). -/
private def extractConflict (g : MVarId) : TacticM (Array Name) := do
  let target ← instantiateMVars (← g.getType)
  let decl ← g.getDecl
  -- Collect candidate hypotheses (non-aux, non-type)
  let mut candidates : Array (FVarId × Name) := #[]
  for ldecl in decl.lctx do
    if ldecl.isAuxDecl then continue
    let tp ← instantiateMVars ldecl.type
    if tp.isSort then continue  -- skip type declarations
    candidates := candidates.push (ldecl.fvarId, ldecl.userName)
  -- Greedy minimization: try removing each candidate
  let mut neededIds : Array FVarId := candidates.map Prod.fst
  for (fid, _) in candidates do
    let reduced := neededIds.filter (· != fid)
    -- Build a fresh context with only the reduced set
    let mut freshCtx : LocalContext := {}
    for rid in reduced do
      if let some rdecl := decl.lctx.find? rid then
        freshCtx := freshCtx.addDecl rdecl
    let stillDead ← checkDeadInCtx freshCtx #[] target
    if stillDead then
      neededIds := reduced
  -- Map back to names
  let mut names : Array Name := #[]
  for fid in neededIds do
    if let some ldecl := decl.lctx.find? fid then
      names := names.push ldecl.userName
  return names

/-! ## `report_obligations` tactic

Enhanced obligation reporting with realizability analysis and conflict extraction.
Each obligation is tagged:
  • [live]  — appears satisfiable
  • [DEAD]  — precondition implies ¬postcondition; no filling can work
    → conflict set is extracted and added to the nogood database
-/

elab "report_obligations" : tactic => do
  let goals ← getUnsolvedGoals
  if goals.isEmpty then return
  let mut msgs : Array MessageData := #[]
  let mut deadCount : Nat := 0
  let mut conflicts : Array Conflict := #[]
  let mut idx : Nat := 0
  for g in goals do
    let decl ← g.getDecl
    let target ← instantiateMVars decl.type
    let fmtTarget ← ppExpr target
    -- Collect non-auxiliary hypotheses for display
    let mut hyps : Array MessageData := #[]
    for ldecl in decl.lctx do
      if !ldecl.isAuxDecl then
        let tp ← instantiateMVars ldecl.type
        let fmtTp ← ppExpr tp
        hyps := hyps.push m!"{ldecl.userName} : {fmtTp}"
    let hypsMsg := MessageData.joinSep hyps.toList ", "
    -- Check realizability
    let isDead ← checkObligationDead g
    if isDead then
      deadCount := deadCount + 1
      -- Extract minimal conflict
      let conflictHyps ← extractConflict g
      let conflictNames := conflictHyps.map toString
      let conflictMsg := MessageData.joinSep (conflictNames.toList.map (m!"{·}")) ", "
      msgs := msgs.push m!"  [DEAD] □{toString idx}: \{ {hypsMsg} } hole \{ {fmtTarget} }"
      msgs := msgs.push m!"    ⮑ conflict: \{ {conflictMsg} } ⊢ {fmtTarget} is unsatisfiable"
      -- Get method name from context if available
      let methodName := (← getDeclName?).getD `unknown
      conflicts := conflicts.push {
        methodName := methodName
        oblIdx := idx
        hyps := conflictHyps
        target := fmtTarget
      }
    else
      msgs := msgs.push m!"  [live] □{toString idx}: \{ {hypsMsg} } hole \{ {fmtTarget} }"
    idx := idx + 1
  -- Summary
  let summary := if deadCount != 0
    then m!"UNREALIZABLE ({toString deadCount} dead obligation(s) out of {toString goals.length})"
    else m!"{toString goals.length} open obligation(s), all appear live"
  msgs := #[summary] ++ msgs
  -- Add conflicts to nogood database
  if !conflicts.isEmpty then
    nogoodDB.modify (· ++ conflicts)
    let allNogoods ← nogoodDB.get
    if allNogoods.size > conflicts.size then
      msgs := msgs.push m!"  Nogood database now has {toString allNogoods.size} conflict(s)"
  if deadCount != 0 then
    logWarning (MessageData.joinSep msgs.toList "\n")
  else
    logInfo (MessageData.joinSep msgs.toList "\n")
  -- Close all goals with sorry
  for g in goals do
    let tp ← instantiateMVars (← g.getType)
    g.assign (← mkSorry tp (synthetic := true))
  setGoals []

/-! ## `show_nogoods` command

Display all accumulated conflicts in the nogood database.
-/

syntax "show_nogoods" : command

elab_rules : command
  | `(command| show_nogoods) => do
    let db ← nogoodDB.get
    if db.isEmpty then
      logInfo m!"Nogood database is empty — no conflicts discovered yet."
    else
      let mut msgs : Array MessageData := #[]
      msgs := msgs.push m!"Nogood database ({toString db.size} conflict(s)):"
      for h : i in [:db.size] do
        let c := db[i]
        let conflictNames := c.hyps.map toString
        let conflictMsg := MessageData.joinSep (conflictNames.toList.map (m!"{·}")) ", "
        msgs := msgs.push m!"  N{toString i}: \{ {conflictMsg} } ⊢ {c.target} — from {c.methodName}"
      logInfo (MessageData.joinSep msgs.toList "\n")

/-! ## `prove_refine` command

Like `prove_partial` but uses `report_obligations` instead of `report_and_sorry`,
providing realizability analysis with conflict extraction.
-/

syntax "prove_refine" ident "by" tacticSeq : command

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
