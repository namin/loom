/-
  Commitment-Guided Refinement: Integer Division

  Demonstrates the core refinement workflow with realizability analysis:
    1. Sketch with holes → LIVE obligations guide what to fill
    2. Wrong partial fill → DEAD obligation detected, conflict extracted
    3. Conflict identifies which commitments are responsible
    4. Correct fill → fully verified

  The conflict set is the key payoff: instead of just "failed," the system
  says "commitments {invariant_1, require_1} jointly make this obligation
  unsatisfiable — retract one of them."
-/
import CaseStudies.Velvet.Std
import CaseStudies.Velvet.Refine

set_option loom.semantics.termination "partial"
set_option loom.semantics.choice "demonic"

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 1: Sketch — commit to spec, structure, and invariant; leave body open
-- ════════════════════════════════════════════════════════════════════════════
--
-- Commitments: specification, loop structure, invariant a = b*q + r ∧ 0 ≤ r
-- Open: initialization, loop body

section step1_sketch

method divModSketch (a : Int) (b : Int) (mut q : Int) (mut r : Int) return (u : Unit)
  require a ≥ 0
  require b > 0
  ensures a = b * q + r
  ensures 0 ≤ r ∧ r < b
do
  hole! "init"
  while b ≤ r
    invariant a = b * q + r
    invariant 0 ≤ r
  do
    hole! "body"
  return

-- Result: 2 LIVE obligations for the init hole.
--   □0: { b > 0, a ≥ 0 } hole { a = b * qOld + rOld }
--   □0: { b > 0, a ≥ 0 } hole { 0 ≤ rOld }
-- Reading: init must establish a = b*q + r and 0 ≤ r.
-- Solution: q := 0, r := a → a = b*0 + a ✓, 0 ≤ a ✓
prove_refine divModSketch by loom_solve

end step1_sketch

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 2: Partial fill — commit to init and r := r - b; hole for the rest
-- ════════════════════════════════════════════════════════════════════════════
--
-- New commitments:
--   C1: q := 0
--   C2: r := a
--   C3: r := r - b  (in the loop body)
-- Open: what else to do in the body after r := r - b

section step2_wrong

method divModWrong (a : Int) (b : Int) (mut q : Int) (mut r : Int) return (u : Unit)
  require a ≥ 0
  require b > 0
  ensures a = b * q + r
  ensures 0 ≤ r ∧ r < b
do
  commit! "C1: q := 0" do q := 0
  commit! "C2: r := a" do r := a
  while b ≤ r
    invariant a = b * q + r
    invariant 0 ≤ r
  do
    commit! "C3: r := r - b" do r := r - b
    hole! "restore invariant"
  return

-- Result: UNREALIZABLE! The obligation after r := r - b is DEAD.
--
--   [DEAD] □0: { invariant_1 : a = b * 0 + r, require_1 : b > 0, ... }
--          hole { a = b * 0 + (r - b) }
--
--   ⮑ conflict: { a, b, require_1, r, invariant_1 }
--
-- Why: invariant_1 says a = r (since b*0 = 0).
--      The goal requires a = r - b.
--      Together: r = r - b, so b = 0. But require_1 says b > 0.
--
-- The conflict tells us: commitments C1 (q := 0) and C3 (r := r - b)
-- are jointly incompatible — after decrementing r, the invariant
-- a = b*q + r can only hold if q is also updated.
prove_refine divModWrong by loom_solve

end step2_wrong

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 3: Fix guided by the conflict — add q := q + 1
-- ════════════════════════════════════════════════════════════════════════════
--
-- The conflict {invariant_1, require_1} plus goal a = b*0 + (r-b) tells us:
-- the "b*0" in the invariant (reflecting q = 0 at the hole point) is the
-- problem. After r := r - b, we need a = b*q' + (r-b), which works if
-- q' = q + 1: a = b*(q+1) + (r-b) = b*q + b + r - b = b*q + r = a ✓

section step3_correct

method divMod (a : Int) (b : Int) (mut q : Int) (mut r : Int) return (u : Unit)
  require a ≥ 0
  require b > 0
  ensures a = b * q + r
  ensures 0 ≤ r ∧ r < b
do
  q := 0
  r := a
  while b ≤ r
    invariant a = b * q + r
    invariant 0 ≤ r
  do
    r := r - b
    q := q + 1
  return

-- Fully verified — no obligations remain.
prove_filled divMod by loom_solve

end step3_correct
