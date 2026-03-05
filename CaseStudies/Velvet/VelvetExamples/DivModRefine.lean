/-
  Commitment-Guided Refinement: Integer Division

  Demonstrates DEAD obligation detection. When a partial fill creates
  an obligation whose preconditions contradict the postcondition,
  `prove_refine` identifies the obligation as DEAD — meaning no code
  can fill that hole with the current commitments.

  This is the key payoff of realizability checking: instead of just
  saying "not yet verified," the system says "this combination of
  commitments is provably doomed."
-/
import CaseStudies.Velvet.Std
import CaseStudies.Velvet.Refine

set_option loom.semantics.termination "partial"
set_option loom.semantics.choice "demonic"

-- ════════════════════════════════════════════════════════════════════════════
-- ATTEMPT 1: Sketch with two holes
-- ════════════════════════════════════════════════════════════════════════════
--
-- Commitments so far:
--   • Specification: a = b*q + r ∧ 0 ≤ r < b
--   • Loop structure: while b ≤ r
--   • Invariant: a = b*q + r ∧ 0 ≤ r
-- Open: init, loop body

section attempt1

method divModA1 (a : Int) (b : Int) (mut q : Int) (mut r : Int) return (u : Unit)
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

-- Both obligations should be LIVE (the init hole needs to establish
-- the invariant, which is clearly possible).
prove_refine divModA1 by loom_solve

end attempt1

-- ════════════════════════════════════════════════════════════════════════════
-- ATTEMPT 2: Fill init, partially fill body — DEAD!
-- ════════════════════════════════════════════════════════════════════════════
--
-- From attempt 1's obligations, the agent fills:
--   • init: q := 0, r := a  (satisfies a = b*0 + a and 0 ≤ a)
--   • body: commit to r := r - b, leave the rest as a hole
--
-- After r := r - b with q unchanged, the invariant requires:
--   a = b*q + (r - b)
-- But from the invariant entry: a = b*q + r
-- Subtracting: 0 = -b, i.e., b = 0. But b > 0!
--
-- The obligation is DEAD: no code after r := r - b can restore the
-- invariant without also modifying q. The realizability checker should
-- detect this.

section attempt2

method divModA2 (a : Int) (b : Int) (mut q : Int) (mut r : Int) return (u : Unit)
  require a ≥ 0
  require b > 0
  ensures a = b * q + r
  ensures 0 ≤ r ∧ r < b
do
  commit! "C1: init q := 0" do q := 0
  commit! "C2: init r := a" do r := a
  while b ≤ r
    invariant a = b * q + r
    invariant 0 ≤ r
  do
    commit! "C3: r := r - b" do r := r - b
    hole! "restore invariant"
  return

-- The obligation for restoring the invariant after r := r - b should
-- be DEAD, since the hypotheses (a = b*0 + r, b > 0) contradict the
-- goal (a = b*0 + (r - b)).
prove_refine divModA2 by loom_solve

end attempt2

-- ════════════════════════════════════════════════════════════════════════════
-- ATTEMPT 3: Correct fill — all obligations resolved
-- ════════════════════════════════════════════════════════════════════════════
--
-- The DEAD obligation tells the agent: after r := r - b, the invariant
-- a = b*q + r cannot be restored without modifying q. The fix is to
-- also increment q, so a = b*(q+1) + (r-b) = b*q + b + r - b = b*q + r. ✓

section attempt3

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

prove_filled divMod by loom_solve

end attempt3
