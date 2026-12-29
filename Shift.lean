module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.GCDMonoid.Basic

@[expose] public section

namespace Separation

/-- The factors p and q occur at distinct positions in the factorial. -/
private lemma two_factors {p d q n : ℕ} (hp : 0 < p) (hlt : p < q)
    (hd : d ∣ q) (hl : q ≤ n) : d * p ∣ n.factorial := by
  apply Nat.dvd_trans _ (Nat.factorial_dvd_factorial hl)
  cases q with
  | zero => omega
  | succ r =>
    rw [Nat.factorial_succ]
    exact Nat.mul_dvd_mul hd (Nat.dvd_factorial hp (by omega))

-- Keep hn in the public signature for uniformity. The gap classification works for all n.
set_option linter.unusedVariables false in
/-- A nonzero gap of size at most n is a prime above n/2 or itself a kth power.
In the latter case, the gap is a unitary divisor of m^k. -/
theorem shift_form (n m k : ℕ) (hn : 8 ≤ n) (hk : 2 ≤ k)
    (hd : (n.factorial : ℤ) - (m : ℤ)^k ≠ 0)
    (h : |(n.factorial : ℤ) - (m : ℤ)^k| ≤ n) :
    (∃ p : ℕ, p.Prime ∧ n < 2*p ∧ p ≤ n ∧
      (m^k = n.factorial + p ∨ m^k + p = n.factorial)) ∨
    (∃ a : ℕ, 1 ≤ a ∧ a^k ≤ n ∧
      (m^k = n.factorial + a^k ∨ m^k + a^k = n.factorial)) := by
  rw [← Nat.cast_pow] at hd h
  rw [abs_le] at h
  obtain ⟨d, hpos, hle, he⟩ : ∃ d : ℕ, 0 < d ∧ d ≤ n ∧
      (m^k = n.factorial + d ∨ m^k + d = n.factorial) := by
    rcases le_total n.factorial (m^k) with hb | hb
    · exact ⟨m^k - n.factorial, by omega, by omega, Or.inl (by omega)⟩
    · exact ⟨n.factorial - m^k, by omega, by omega, Or.inr (by omega)⟩
  by_cases hh : d.Prime ∧ n < 2*d
  · exact Or.inl ⟨d, hh.1, hh.2, hle, he⟩
  right
  have df : d ∣ n.factorial := Nat.dvd_factorial hpos hle
  have dm : d ∣ m^k := by
    rcases he with eq | eq
    · rw [eq]
      exact Nat.dvd_add df (dvd_refl d)
    · apply (Nat.dvd_add_iff_left (dvd_refl d)).mpr
      rw [eq]
      exact df
  obtain ⟨u, hu⟩ := dm
  have hcop : d.Coprime u := by
    apply Nat.coprime_of_dvd'
    intro p hp hpd hpu
    have h1 : d*p ∣ n.factorial := by
      rcases lt_or_eq_of_le (Nat.le_of_dvd hpos hpd) with hlt | ep
      · exact two_factors hp.pos hlt (dvd_refl d) hle
      · have hdp : d.Prime := ep ▸ hp
        have hs : 2*d ≤ n := le_of_not_gt fun hnd => hh ⟨hdp, hnd⟩
        exact two_factors hp.pos (by omega : p < 2*d) (Nat.dvd_mul_left d 2) hs
    have h2 : d*p ∣ m^k := by
      rw [hu]
      exact Nat.mul_dvd_mul_left d hpu
    have h3 : d*p ∣ d := by
      rcases he with eq | eq
      · rw [eq] at h2
        exact (Nat.dvd_add_iff_right h1).mpr h2
      · rw [← eq] at h1
        exact (Nat.dvd_add_iff_right h2).mpr h1
    have hle1 := Nat.le_of_dvd hpos h3
    have hle2 := Nat.mul_le_mul_left d hp.two_le
    omega
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp hcop)) hu.symm
  have ha0 : 1 ≤ a := by
    by_contra bad
    have az : a = 0 := by omega
    rw [az, zero_pow (by omega : k ≠ 0)] at ha
    omega
  exact ⟨a, ha0, ha ▸ hle, ha ▸ he⟩

/-- A Bertrand prime has valuation one in n!, excluding every proper power. -/
theorem ne_pow_fac (n m k : ℕ) (hn : 8 ≤ n) (hk : 2 ≤ k) :
    (n.factorial : ℤ) - (m : ℤ)^k ≠ 0 := by
  intro he
  have heq : n.factorial = m^k := by exact_mod_cast (sub_eq_zero.mp he)
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have hl : p ≤ n := by omega
  have hg : n < 2*p := by omega
  have hp2 : n < p^2 := by
    rw [pow_two]
    exact hg.trans_le (Nat.mul_le_mul_right p hp.two_le)
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) hp2
  have single : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  have hlow : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hl)
  have hupp : n / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hg
  have e : n.factorial.factorization p = 1 := by
    rw [Nat.factorization_factorial hp hlog]
    simpa [single] using (show n/p = 1 by omega)
  rw [heq, Nat.factorization_pow] at e
  have e' : k * m.factorization p = 1 := by simpa using e
  have hd : k ∣ 1 := ⟨_, e'.symm⟩
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

end Separation
