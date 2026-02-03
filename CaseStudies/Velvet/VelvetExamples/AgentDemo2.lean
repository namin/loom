/-
  Agentic Demo 2: Sort Three Integers

  A harder example with six holes — one per branch of a comparison tree.
  The agent sketches the branching structure but leaves every assignment as
  a hole. The obligations (with their tight branch conditions) guide which
  permutation to use in each branch.
-/
import CaseStudies.Velvet.Std
import CaseStudies.Velvet.Hole

set_option loom.semantics.termination "partial"
set_option loom.semantics.choice "demonic"

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 1: Sketch
-- ════════════════════════════════════════════════════════════════════════════
--
-- Given three integers a, b, c, produce p ≤ q ≤ r that are a permutation.
-- The agent commits to a comparison tree (if a ≤ b then ... else ...) with
-- nested comparisons, producing 6 branches — one for each total ordering.
-- All assignments are left as holes.

section sort3Sketch

method sort3Sketch (a : Int) (b : Int) (c : Int)
    (mut p : Int) (mut q : Int) (mut r : Int) return (u : Unit)
  ensures p ≤ q ∧ q ≤ r
  ensures p + q + r = a + b + c
  ensures (p = a ∨ p = b ∨ p = c)
  ensures (r = a ∨ r = b ∨ r = c)
do
  if a ≤ b then
    if b ≤ c then
      hole! "a ≤ b ≤ c"
    else if a ≤ c then
      hole! "a ≤ c < b"
    else
      hole! "c < a ≤ b"
  else
    if a ≤ c then
      hole! "b < a ≤ c"
    else if b ≤ c then
      hole! "b ≤ c < a"
    else
      hole! "c < b < a"
  return

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 2: Probe
-- ════════════════════════════════════════════════════════════════════════════
--
-- 24 obligations (6 branches × 4 ensures clauses). Each obligation carries
-- the branch conditions as tight preconditions. Grouping by branch:
--
--   Branch 1: { a ≤ b, b ≤ c }             →  a ≤ b ≤ c
--   Branch 2: { a ≤ b, ¬b ≤ c, a ≤ c }     →  a ≤ c < b
--   Branch 3: { a ≤ b, ¬b ≤ c, ¬a ≤ c }    →  c < a ≤ b
--   Branch 4: { ¬a ≤ b, a ≤ c }             →  b < a ≤ c
--   Branch 5: { ¬a ≤ b, ¬a ≤ c, b ≤ c }    →  b ≤ c < a
--   Branch 6: { ¬a ≤ b, ¬a ≤ c, ¬b ≤ c }   →  c < b < a
--
-- For each branch, the postconditions require:
--   pOld ≤ qOld ∧ qOld ≤ rOld    (sorted)
--   pOld + qOld + rOld = a+b+c    (sum preserved)
--   pOld ∈ {a,b,c}, rOld ∈ {a,b,c}  (permutation)
--
-- Reading the ordering from each branch's precondition directly tells us
-- which value goes to p (smallest), q (middle), r (largest).

prove_partial sort3Sketch by loom_solve

end sort3Sketch

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 3: Fill
-- ════════════════════════════════════════════════════════════════════════════
--
-- Each hole is filled by reading the branch conditions and assigning
-- p := smallest, q := middle, r := largest.

section sort3Filled

method sort3 (a : Int) (b : Int) (c : Int)
    (mut p : Int) (mut q : Int) (mut r : Int) return (u : Unit)
  ensures p ≤ q ∧ q ≤ r
  ensures p + q + r = a + b + c
  ensures (p = a ∨ p = b ∨ p = c)
  ensures (r = a ∨ r = b ∨ r = c)
do
  if a ≤ b then
    if b ≤ c then
      -- { a ≤ b, b ≤ c } → a ≤ b ≤ c
      p := a; q := b; r := c
    else if a ≤ c then
      -- { a ≤ b, ¬b ≤ c, a ≤ c } → a ≤ c < b
      p := a; q := c; r := b
    else
      -- { a ≤ b, ¬b ≤ c, ¬a ≤ c } → c < a ≤ b
      p := c; q := a; r := b
  else
    if a ≤ c then
      -- { ¬a ≤ b, a ≤ c } → b < a ≤ c
      p := b; q := a; r := c
    else if b ≤ c then
      -- { ¬a ≤ b, ¬a ≤ c, b ≤ c } → b ≤ c < a
      p := b; q := c; r := a
    else
      -- { ¬a ≤ b, ¬a ≤ c, ¬b ≤ c } → c < b < a
      p := c; q := b; r := a
  return

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 4: Verify
-- ════════════════════════════════════════════════════════════════════════════

prove_filled sort3 by loom_solve

end sort3Filled
