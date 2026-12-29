module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.Choose.Basic

/-!
Local reductions for the square case of factorial separation.
Only quadratic reciprocity and elementary divisibility are needed.
-/

@[expose] public section

namespace Separation

private theorem square_mod_eight (m : ℕ) :
    m^2 % 8 = 0 ∨ m^2 % 8 = 4 ∨ (m^2 % 8 = 1 ∧ m % 2 = 1) := by
  have h : ∀ r : ℕ, r < 8 → r^2 % 8 = 0 ∨ r^2 % 8 = 4 ∨
      (r^2 % 8 = 1 ∧ r % 2 = 1) := by decide
  specialize h (m % 8) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_mod_of_dvd m (by decide : 2 ∣ 8), ← Nat.pow_mod] at h
  exact h

private theorem all_squares_of_prime_squares (p : ℕ)
    (h : ∀ q : ℕ, q.Prime → q < p → IsSquare (q : ZMod p)) (k : ℕ) :
    k < p → IsSquare (k : ZMod p) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hl
    by_cases hz : k = 0
    · exact ⟨0, by simp [hz]⟩
    by_cases ho : k = 1
    · exact ⟨1, by simp [ho]⟩
    obtain ⟨q, hq, r, hr⟩ := Nat.exists_prime_and_dvd ho
    have hpos : 0 < r := Nat.pos_of_ne_zero (fun h => hz (by simp [hr, h]))
    have hlt : r < k := by
      rw [hr]
      exact lt_mul_of_one_lt_left hpos hq.one_lt
    have hqk : q ≤ k := hr.symm ▸ Nat.le_mul_of_pos_right q hpos
    rw [hr, Nat.cast_mul]
    exact (h q hq (hqk.trans_lt hl)).mul (ih r hlt (hlt.trans hl))

/-- In a square equation, a prime shift in the upper half of [1,n] is impossible.
A square modulo 8 fixes the sign of the discriminant. Reciprocity would then make
every smaller prime a square modulo p, contradicting the existence of a nonsquare. -/
theorem square_prime (n m p : ℕ) (hn : 8 ≤ n) (hp : Nat.Prime p)
    (hlo : n < 2*p) (hhi : p ≤ n)
    (he : m^2 = n.factorial + p ∨ m^2 + p = n.factorial) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpodd := (hp.mod_two_eq_one_iff_ne_two).mpr hp2
  have fac8 : n.factorial % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by decide) hn)
  have hm := square_mod_eight m
  have hs : ∀ q : ℕ, q.Prime → q < p → IsSquare (q : ZMod p) := by
    intro q hq hqp
    by_cases hq2 : q = 2
    · subst q
      rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff hp2]
      omega
    let : Fact q.Prime := ⟨hq⟩
    have facq : (n.factorial : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr
        (Nat.dvd_factorial hq.pos (Nat.le_trans hqp.le hhi))
    rcases he with he | he
    · have hm1 : p % 4 = 1 := by omega
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hm1 hq2).mpr
      have hsq := congrArg (fun k : ℕ => (k : ZMod q)) he
      simp only [Nat.cast_pow, Nat.cast_add, facq, zero_add] at hsq
      exact ⟨m, hsq.symm.trans (pow_two _)⟩
    · have hm3 : p % 4 = 3 := by omega
      have hsq := congrArg (fun k : ℕ => (k : ZMod q)) he
      simp only [Nat.cast_pow, Nat.cast_add, facq] at hsq
      have hnz : ((-(p : ℤ) : ℤ) : ZMod q) ≠ 0 := by
        simpa only [Int.cast_neg, Int.cast_natCast, neg_ne_zero] using
          (ZMod.prime_ne_zero q p hqp.ne)
      have hqo := (hq.mod_two_eq_one_iff_ne_two).mpr hq2
      rw [← legendreSym.eq_one_iff' p (ZMod.prime_ne_zero p q hqp.ne'),
          legendreSym.quadratic_reciprocity' hq2 hp2,
          Nat.mul_comm (q/2) (p/2), pow_mul,
          ZMod.neg_one_pow_div_two_of_three_mod_four hm3,
          ← ZMod.χ₄_eq_neg_one_pow hqo, ← legendreSym.at_neg hq2,
          legendreSym.eq_one_iff q hnz]
      rw [Int.cast_neg, Int.cast_natCast]
      exact ⟨m, (eq_neg_of_add_eq_zero_left hsq).symm.trans (pow_two _)⟩
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare
    (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; exact hp2)
  apply hx
  simpa using all_squares_of_prime_squares p hs x.val x.val_lt

private theorem room_for_eight (n a : ℕ) (hn : 8 ≤ n)
    (ha : 1 ≤ a) (ha2 : a^2 ≤ n) : a^2 * 8 ∣ n.factorial := by
  by_cases h : a ≤ 3
  · have hsmall : ∀ r : ℕ, r < 4 → 1 ≤ r → r^2 * 8 ∣ Nat.factorial 8 := by decide
    exact (hsmall a (by omega) ha).trans (Nat.factorial_dvd_factorial hn)
  have hab : a + a + 4 ≤ n := by
    have hab' := Nat.mul_le_mul_left a (show 4 ≤ a by omega)
    rw [pow_two] at ha2
    omega
  have hd := Nat.dvd_factorial ha (Nat.le_refl a)
  have hd2 : a^2 ∣ (a+a).factorial := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hd hd).trans (Nat.factorial_mul_factorial_dvd_factorial_add a a)
  exact (Nat.mul_dvd_mul hd2 (by decide : 8 ∣ Nat.factorial 4)).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add (a+a) 4).trans
      (Nat.factorial_dvd_factorial hab))

/-- A square shift forces the positive sign and an odd quotient of the square root. -/
theorem square_factor (n m a : ℕ) (hn : 8 ≤ n) (ha : 1 ≤ a) (ha2 : a^2 ≤ n)
    (he : m^2 = n.factorial + a^2 ∨ m^2 + a^2 = n.factorial) :
    ∃ b : ℕ, Odd b ∧ n.factorial = a^2 * (b^2 - 1) := by
  obtain ⟨t, ht⟩ := room_for_eight n a hn ha ha2
  rw [Nat.mul_assoc] at ht
  have haF : a^2 ∣ n.factorial := ⟨_, ht⟩
  have ham : a ∣ m := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rcases he with he | he
    · rw [he]
      exact Nat.dvd_add haF (dvd_refl _)
    · exact (Nat.dvd_add_left (dvd_refl _)).mp (he.symm ▸ haF)
  obtain ⟨b, rfl⟩ := ham
  have hap : 0 < a^2 := Nat.pow_pos ha
  have hb := square_mod_eight b
  rcases he with he | he
  · rw [mul_pow, ht, ← Nat.mul_succ] at he
    have hbe := Nat.mul_left_cancel hap he
    refine ⟨b, Nat.odd_iff.mpr (by omega), ?_⟩
    rw [ht, hbe, Nat.succ_sub_one]
  · rw [mul_pow, ht, ← Nat.mul_succ] at he
    have hbe := Nat.mul_left_cancel hap he
    omega

end Separation
