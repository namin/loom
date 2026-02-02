/-
  Examples of partial programs with holes in Velvet.

  Demonstrates the workflow:
  1. Write a method with `hole!` placeholders
  2. Use `prove_partial` to verify complete parts and report obligations
  3. Fill the holes and use `prove_filled` (or `prove_correct`) for full verification
-/
import CaseStudies.Velvet.Std
import CaseStudies.Velvet.Hole

set_option loom.semantics.termination "partial"
set_option loom.semantics.choice "demonic"

/-! ## Example 1: Max with a hole in the else branch

The then-branch (`m := y`) is fully specified. The else-branch is left as a
`hole!`, generating an obligation that any filling must satisfy.
-/
section maxWithHole

method maxWithHole (x : Int) (y : Int) (mut m : Int) return (u : Unit)
  ensures (m = x ∨ m = y) ∧ x ≤ m ∧ y ≤ m
do
  if x ≤ y then
    m := y
  else
    hole! "else branch"
  return

-- Partially verify: the then-branch is discharged, the else-branch becomes an obligation.
prove_partial maxWithHole by loom_solve

end maxWithHole

/-! ## Example 2: Max fully implemented

The same specification, but with both branches filled in. Full verification
succeeds without sorry.
-/
section maxFilled

method maxFilled (x : Int) (y : Int) (mut m : Int) return (u : Unit)
  ensures (m = x ∨ m = y) ∧ x ≤ m ∧ y ≤ m
do
  if x ≤ y then
    m := y
  else
    m := x
  return

-- Fully verified — no obligations remain.
prove_filled maxFilled by loom_solve

end maxFilled

/-! ## Example 3: Simple function with hole as entire body

Demonstrates that `hole!` followed by a dummy return generates an obligation
for the full postcondition.
-/
section addOneHole

method addOneHole (x : Int) return (r : Int)
  ensures r = x + 1
do
  hole! "implement addOne"
  return 0

-- The obligation is the entire postcondition since the body is just a hole + dummy return.
prove_partial addOneHole by loom_solve

end addOneHole

/-! ## Example 4: Filled version of addOne -/
section addOneFilled

method addOneFilled (x : Int) return (r : Int)
  ensures r = x + 1
do
  return x + 1

prove_filled addOneFilled by loom_solve

end addOneFilled
