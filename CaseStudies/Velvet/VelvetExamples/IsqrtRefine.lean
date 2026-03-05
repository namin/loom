/-
  Commitment-Guided Refinement: Integer Square Root

  A more complex example showing commitment interaction in a binary
  search over integers. The invariant, branch condition, and updates
  are tightly coupled — wrong choices in one affect the others.

  Note: full verification requires nonlinear arithmetic (nlinarith),
  which loom_solve doesn't currently support. We focus on the
  refinement workflow and dead detection.
-/
import CaseStudies.Velvet.Std
import CaseStudies.Velvet.Refine

set_option loom.semantics.termination "partial"
set_option loom.semantics.choice "demonic"

-- ════════════════════════════════════════════════════════════════════════════
-- ATTEMPT 1: Correct invariant, holes in body — obligations are LIVE
-- ════════════════════════════════════════════════════════════════════════════

section attempt1

method isqrtA1 (x : Int) (mut lo : Int) (mut hi : Int) return (r : Int)
  require x ≥ 0
  ensures r * r ≤ x
  ensures x < (r + 1) * (r + 1)
do
  lo := 0
  hi := x + 1
  while lo + 1 < hi
    invariant 0 ≤ lo
    invariant lo * lo ≤ x
    invariant x < hi * hi
  do
    let mid := (lo + hi) / 2
    if mid * mid ≤ x then
      hole! "update lo"
    else
      hole! "update hi"
  return lo

-- Obligations should be LIVE: both branches have satisfiable postconditions.
prove_refine isqrtA1 by loom_solve

end attempt1

-- ════════════════════════════════════════════════════════════════════════════
-- ATTEMPT 2: Wrong update — lo := lo + 1 instead of lo := mid
-- ════════════════════════════════════════════════════════════════════════════
--
-- With mid*mid ≤ x, we need the new lo to satisfy lo'*lo' ≤ x.
-- Setting lo := lo + 1 (instead of mid) doesn't use the branch info.
-- The invariant lo'*lo' ≤ x becomes (lo+1)*(lo+1) ≤ x, which is NOT
-- implied by mid*mid ≤ x and lo*lo ≤ x alone (lo+1 could exceed mid).
-- This should show as DEAD when lo+1 > mid is possible.

-- ════════════════════════════════════════════════════════════════════════════
-- ATTEMPT 2: Swapped branches — DEAD!
-- ════════════════════════════════════════════════════════════════════════════
--
-- The agent accidentally swaps which branch gets lo := mid vs hi := mid.
-- In the then-branch (mid*mid ≤ x), setting hi := mid requires
-- x < mid*mid (the hi invariant). But we know mid*mid ≤ x!
-- Contradiction → DEAD.

section attempt2

method isqrtA2 (x : Int) (mut lo : Int) (mut hi : Int) return (r : Int)
  require x ≥ 0
  ensures r * r ≤ x
  ensures x < (r + 1) * (r + 1)
do
  lo := 0
  hi := x + 1
  while lo + 1 < hi
    invariant 0 ≤ lo
    invariant lo * lo ≤ x
    invariant x < hi * hi
  do
    let mid := (lo + hi) / 2
    if mid * mid ≤ x then
      -- WRONG: should be lo := mid, not hi := mid
      commit! "WRONG: hi := mid when mid²≤x" do hi := mid
    else
      commit! "WRONG: lo := mid when mid²>x" do lo := mid
  return lo

-- Both branches should be DEAD:
--   Then-branch: {mid*mid ≤ x} must establish {x < mid*mid} → contradiction
--   Else-branch: {¬(mid*mid ≤ x)} must establish {mid*mid ≤ x} → contradiction
prove_refine isqrtA2 by loom_solve

end attempt2
