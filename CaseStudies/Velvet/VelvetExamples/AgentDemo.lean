/-
  Agentic Velvet Programming with Olive
  ======================================

  This file demonstrates an agentic workflow for writing verified Velvet programs
  using Claude Code. The agent follows a four-step loop:

    1. **Sketch**  — Write a method with `hole!` placeholders for unknown parts.
                     The agent commits to the specification (pre/postconditions),
                     control flow (branches, loops), and loop invariants, but
                     leaves concrete computations as holes.

    2. **Probe**   — Run `prove_partial` and build with `lake build`. Lean's
                     `loom_solve` tactic discharges what it can; remaining goals
                     are reported as obligations of the form:

                       □k: { hypotheses } hole { goal }

                     These are the *tight conditions* — the strongest available
                     precondition at each hole (threaded forward through the
                     control flow) paired with the weakest postcondition
                     (threaded backward via WP). They specify exactly what any
                     code filling the hole must accomplish.

    3. **Fill**    — Read each obligation and write code that transforms the
                     precondition into the postcondition. Replace the `hole!`
                     with the concrete implementation.

    4. **Verify**  — Change `prove_partial` to `prove_filled` (or `prove_correct`)
                     and rebuild. If it passes with no sorry, the program is
                     fully verified. If not, iterate.

  `hole!` desugars to `pure ()` — a no-op that doesn't modify any state.
  When `prove_partial` tries to verify the method, `loom_solve` discharges
  what it can, but the goals at hole sites remain unsolved (since `pure ()`
  didn't actually compute anything). Those unsolved goals are exactly the
  obligations — they tell the agent what each hole must accomplish.
-/
import CaseStudies.Velvet.Std
import CaseStudies.Velvet.Hole

set_option loom.semantics.termination "partial"
set_option loom.semantics.choice "demonic"

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 1: Sketch
-- ════════════════════════════════════════════════════════════════════════════
--
-- Task: sort two integers so that a ≤ b afterward, preserving the values.
--
-- The agent decides on:
--   • The signature and spec (two ensures clauses)
--   • The control flow (if x ≤ y then ... else ...)
-- but leaves both branches as holes — it doesn't yet commit to which
-- variable goes where.

section sortTwoSketch

method sortTwoSketch (x : Int) (y : Int) (mut a : Int) (mut b : Int) return (u : Unit)
  ensures a ≤ b
  ensures (a = x ∧ b = y) ∨ (a = y ∧ b = x)
do
  if x ≤ y then
    hole! "when x ≤ y"
  else
    hole! "when x > y"
  return

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 2: Probe
-- ════════════════════════════════════════════════════════════════════════════
--
-- `prove_partial` runs `loom_solve`, which discharges everything it can.
-- Remaining goals are collected by `report_and_sorry` and printed as
-- obligations. Building this file with `lake build` produces:
--
--   Partially verified with 1 obligation(s):
--     □0: { x : ℤ, y : ℤ, aOld : ℤ, bOld : ℤ, if_pos : x ≤ y }
--         hole
--         { aOld ≤ bOld }
--
--   Partially verified with 1 obligation(s):
--     □0: { x : ℤ, y : ℤ, aOld : ℤ, bOld : ℤ, if_pos : x ≤ y }
--         hole
--         { aOld = x ∧ bOld = y ∨ aOld = y ∧ bOld = x }
--
--   Partially verified with 1 obligation(s):
--     □0: { x : ℤ, y : ℤ, aOld : ℤ, bOld : ℤ, if_neg : ¬x ≤ y }
--         hole
--         { aOld ≤ bOld }
--
--   Partially verified with 1 obligation(s):
--     □0: { x : ℤ, y : ℤ, aOld : ℤ, bOld : ℤ, if_neg : ¬x ≤ y }
--         hole
--         { aOld = x ∧ bOld = y ∨ aOld = y ∧ bOld = x }
--
-- Reading the obligations:
--
--   Then-branch (if_pos : x ≤ y):
--     The hole must establish aOld ≤ bOld and the permutation property.
--     Since x ≤ y, setting a := x and b := y satisfies both.
--
--   Else-branch (if_neg : ¬x ≤ y):
--     Same postconditions, but now x > y.
--     Setting a := y and b := x satisfies both.
--
-- (Note: aOld/bOld in the postcondition refer to the *current* values of
-- the mutable variables at the hole site, since `hole!` is `pure ()` and
-- performs no mutation.)

prove_partial sortTwoSketch by loom_solve

end sortTwoSketch

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 3: Fill
-- ════════════════════════════════════════════════════════════════════════════
--
-- Replace each `hole!` with code that satisfies its obligation.
-- The method body is otherwise identical to the sketch.

section sortTwoFilled

method sortTwo (x : Int) (y : Int) (mut a : Int) (mut b : Int) return (u : Unit)
  ensures a ≤ b
  ensures (a = x ∧ b = y) ∨ (a = y ∧ b = x)
do
  if x ≤ y then
    -- Was: hole! "when x ≤ y"
    -- Obligation: { x ≤ y } hole { a ≤ b ∧ permutation }
    -- Fill: since x ≤ y, assigning a := x, b := y gives a ≤ b.
    a := x
    b := y
  else
    -- Was: hole! "when x > y"
    -- Obligation: { ¬x ≤ y } hole { a ≤ b ∧ permutation }
    -- Fill: since x > y, assigning a := y, b := x gives a ≤ b.
    a := y
    b := x
  return

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 4: Verify
-- ════════════════════════════════════════════════════════════════════════════
--
-- `prove_filled` (alias for `prove_correct`) requires a complete proof —
-- no sorry allowed. If `lake build` succeeds without sorry warnings,
-- the program is fully verified.

prove_filled sortTwo by loom_solve

end sortTwoFilled
