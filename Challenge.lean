module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.Ring.Int

public section

/-!
# Factorial separation and the Brocard–Ramanujan equation

The first statement is Conjecture 1.1 of Valmir Krasniqi (arXiv:2610.25661).
Kika Zen-U Hotta states the same bound in Theorem 1.2 of hexagon:2612.02559v1.
Casting to integers before subtracting covers both sides of the factorial.
The second statement includes zero among the candidate indices and roots.
The proof is supplied in the separate RegistrySolution module.
-/

namespace FactorialSeparation

/-- Every perfect power lies strictly outside the interval from n! − n to n! + n
for each natural number n at least eight. -/
theorem separation (n m k : ℕ) (hn : 8 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  sorry

/-- The complete set of whole-number pairs for which a factorial plus one is a square. -/
theorem brocard_pairs (n m : ℕ) :
    n.factorial + 1 = m ^ 2 ↔
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) := by
  sorry

end FactorialSeparation
