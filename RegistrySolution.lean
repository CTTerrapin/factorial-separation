module

public import Corollary

public section

/-! The two checked results under short names for Palomar's Comparator. -/
namespace FactorialSeparation

theorem separation (n m k : ℕ) (hn : 8 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| :=
  Arxiv.«2610.25661».factorial_separation n m k hn hm hk

theorem brocard_pairs (n m : ℕ) :
    n.factorial + 1 = m ^ 2 ↔
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) :=
  Separation.brocard_pairs n m

end FactorialSeparation
