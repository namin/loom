/-
  Partial Programs with Holes for Velvet

  A `hole!` construct in method bodies generates obligations `{P} hole {Q}`
  specifying what any hole-filling must satisfy. A `prove_partial` command
  verifies the complete parts and reports obligations for the holes.

  Key insight: In Olive, `wp(Hole, q) = q`. In Velvet, `wp (pure ()) post = post ()`.
  So a statement-level hole is just `pure ()` at the program level. The "hole-ness"
  is entirely at the verification level: unsolved proof goals after `loom_solve` are
  the obligations.
-/
import CaseStudies.Velvet.Syntax

open Lean Elab Command Term Meta Lean.Parser Tactic

-- Redefine the extension accessors locally (they are private in Syntax.lean)
private def _root_.Lean.SimplePersistentEnvExtension.getHole [Inhabited σ]
    (ext : SimplePersistentEnvExtension α σ)
    [Monad m] [MonadEnv m] : m σ := do
  return ext.getState (<- getEnv)

/-! ## `hole!` syntax

A `doElem` that desugars to `pure ()`. The optional description string is for
documentation only and is dropped during macro expansion. Since
`wp (pure ()) post = post ()`, the hole passes the postcondition through
unchanged — matching Olive exactly.
-/

syntax "hole!" (str)? : doElem

macro_rules
  | `(doElem| hole! $[$desc]?) => `(doElem| pure ())

/-! ## Helper: precondition elaboration

Duplicate of the private `addPreludeToPreCond` from Syntax.lean.
-/

private def addPreludeToPreCond' (pre : Term) (modIds : Array Ident) : CoreM (TSyntax `term) := do
  let mut pre := pre
  for modId in modIds do
    let modIdOld := mkIdent <| modId.getId.appendAfter "Old"
    pre ← `(term| let $modId:ident := $modIdOld:ident; $pre)
  pure pre

/-! ## `report_and_sorry` tactic

After the user's proof tactic runs, this collects any remaining unsolved goals,
reports them as obligations, and closes each with `sorry`.
-/

elab "report_and_sorry" : tactic => do
  let goals ← getUnsolvedGoals
  if goals.isEmpty then return
  let mut msgs : Array MessageData := #[]
  msgs := msgs.push m!"Partially verified with {goals.length} obligation(s):"
  let mut idx : Nat := 0
  for g in goals do
    let decl ← g.getDecl
    let target ← instantiateMVars decl.type
    -- Collect non-auxiliary hypotheses as the precondition context
    let mut hyps : Array MessageData := #[]
    for ldecl in decl.lctx do
      if !ldecl.isAuxDecl then
        let tp ← instantiateMVars ldecl.type
        let fmtTp ← ppExpr tp
        hyps := hyps.push m!"{ldecl.userName} : {fmtTp}"
    let fmtTarget ← ppExpr target
    let hypsMsg := MessageData.joinSep hyps.toList ", "
    msgs := msgs.push m!"  □{toString idx}: \{ {hypsMsg} } hole \{ {fmtTarget} }"
    idx := idx + 1
  logInfo (MessageData.joinSep msgs.toList "\n")
  -- Close all goals with sorry
  for g in goals do
    let tp ← instantiateMVars (← g.getType)
    g.assign (← mkSorry tp (synthetic := true))
  setGoals []

/-! ## `prove_partial` command

Like `prove_correct` but tolerates unsolved goals. After running the user tactic
(typically `loom_solve`), any remaining goals are reported as obligations and
closed with `sorry`.

- Does NOT add `@[loomSpec]` (partial proofs shouldn't be used as specs)
- Does NOT erase from `velvetObligations` (allows re-verification after filling)
-/

syntax "prove_partial" ident "by" tacticSeq : command

@[incremental]
elab_rules : command
  | `(command| prove_partial $name:ident by%$tkp $proof:tacticSeq) => do
    let ctx ← velvetObligations.getHole
    let .some obligation := ctx[name.getId]? | throwError "no obligation found for `{name}`"
    let bindersIdents := obligation.binderIdents
    let ids := obligation.ids
    let ret := obligation.ret
    let pre ← liftCoreM <| addPreludeToPreCond' obligation.pre obligation.modIds
    let post := obligation.post
    let lemmaName := mkIdent <| name.getId.appendAfter "_partial"
    let triple ← `($(mkIdent ``triple))
    let proofSeq ← withRef tkp `(tacticSeq|
      unfold $name
      (try ($proof))
      all_goals report_and_sorry)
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

/-! ## `prove_filled` command

Alias for `prove_correct` with a clearer name for the hole-filling workflow.
After all holes have been filled, use `prove_filled` (or `prove_correct`) to
obtain a full, sorry-free verification.
-/

syntax "prove_filled" ident Termination.suffix "by" tacticSeq : command

elab_rules : command
  | `(command| prove_filled $name:ident $suf:suffix by $proof:tacticSeq) => do
    let cmd ← `(command| prove_correct $name $suf by $proof)
    Command.elabCommand cmd
