module

public import Solution

@[expose] public section

namespace Separation

/-- The complete set of nonnegative solutions to the Brocard–Ramanujan equation. -/
theorem brocard_pairs (n m : ℕ) :
    n.factorial + 1 = m ^ 2 ↔
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) := by
  constructor
  · intro he
    have hn : n < 8 := by
      by_contra! h8
      have hm : 2 ≤ m := by
        by_contra! hm
        have hsmall := Nat.pow_le_pow_left (show m ≤ 1 by omega) 2
        have hpos := Nat.factorial_pos n
        omega
      have hsep := Arxiv.«2610.25661».factorial_separation n m 2 h8 hm (by decide)
      rw [← Nat.cast_pow, ← he, Nat.cast_add, Nat.cast_one,
        show (n.factorial : ℤ) - (n.factorial + 1 : ℤ) = -1 by omega,
        abs_neg, abs_one] at hsep
      omega
    have hm : m = Nat.sqrt (n.factorial + 1) := by rw [he, Nat.sqrt_eq']
    subst m
    revert he
    interval_cases n <;> decide +kernel
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end Separation
