/-
SPDX-License-Identifier: Apache-2.0
Adapted from Brocard/Sharp.lean and Brocard/End.lean in
"Brocard–Ramanujan: the factorials one less than a square"
Alex Berish, Azerite Labs (2026), ORCID 0009-0000-5039-8668
https://github.com/alex-berish/maths/tree/main/brocard-ramanujan

Changes for factorial separation (2026). Allow a square multiplier a², control
the missing prime exponents, and adjust the logarithmic estimates. Generated
by ChatGPT for Chris Tavolieri.
-/
module

public import Brocard.Sharp

@[expose] public section

namespace Separation

open Finset Real Brocard.Kernel Brocard.FiberCalc

noncomputable section

/-- For a prime dividing the square multiplier, the loss is at most two. -/
private lemma sq_uniform (k : ℕ) :
    0.46 * k ≤ award 0 k + award k 0 + 2 := by
  rcases lt_or_ge k 12 with lt | ge
  · interval_cases k <;> norm_num [award, min_def]
  · exact le_trans (paired_large _ ge) (le_add_of_nonneg_right (by norm_num))

/-- At primes outside a use the original factorial weight. At primes of
a the extra term pays for the entire loss. -/
private lemma sq_pointwise {x t z d : ℕ} (sep : x = 0 ∨ t = 0)
    (cut : 12 ≤ (2*z + x) + t ∨ (2*z + x) + t = d) :
    0.46 * ((x:ℝ) + t) ≤ award x t + award t x + W d + 2 * z := by
  by_cases hz : z = 0
  · simp only [hz, mul_zero, zero_add] at cut
    simpa only [hz, Nat.cast_zero, mul_zero, add_zero] using pointwise sep cut
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast show 1 ≤ z by omega
  have h : 0.46 * (↑(x+t):ℝ) ≤ award 0 (x+t) + award (x+t) 0 + W d + 2 * z := by
    linarith only [sq_uniform (x+t), W_nonneg d, hz']
  rcases sep with rfl | rfl
  · simpa only [Nat.zero_add, Nat.cast_zero, zero_add] using h
  · simpa only [Nat.add_zero, Nat.cast_zero, add_zero, add_comm (award x 0)] using h

private lemma sq_log_on_range {n U : ℕ} (h : U ∣ n.factorial) :
    log U = ∑ p ∈ (range (n + 1)).filter Nat.Prime,
      (U.factorization p : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum]
  apply sum_subset
  · intro p hp
    have ne := Finsupp.mem_support_iff.mp hp
    have prime : p.Prime := by
      by_contra bad
      exact ne (Nat.factorization_eq_zero_of_not_prime _ bad)
    have dvd : p ∣ U := by
      by_contra bad
      exact ne (Nat.factorization_eq_zero_of_not_dvd bad)
    exact mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (prime_le_of_dvd prime (dvd.trans h))), prime⟩
  · intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]

private lemma sq_paired {U V n a : ℕ} (hn : 49152 ≤ n)
    (he : 4 * ((a^2 * U) * V) = n.factorial)
    (ha : 0 < a) (hv : 0 < V) (h : U = V + 1)
    (da : a ∣ n.factorial) (du : U ∣ n.factorial) (dv : V ∣ n.factorial) :
    0.46 * log ((U : ℝ) * V) ≤
      total n U V + total n V U + cost n + 2 * log a := by
  have up : 0 < U := by omega
  rw [log_mul (by positivity) (by positivity), sq_log_on_range du, sq_log_on_range dv,
      sq_log_on_range da]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (prime_le_cost n)) le_rfl)
  simp only [total, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have pr := (mem_filter.mp hp).2
  have cut := first_quotient hn pr (by positivity : 0 < a^2 * U) hv he
  have eq : (a^2 * U).factorization p = 2 * a.factorization p + U.factorization p := by
    rw [Nat.factorization_mul (by positivity) up.ne', Nat.factorization_pow]
    simp
  rw [eq] at cut
  have h1 := sq_pointwise (atom_or h p pr) cut
  have h2 := mul_le_mul_of_nonneg_right h1 (log_natCast_nonneg p)
  linarith only [h2]

private lemma sq_finish (bound : SignedBound)
    {U V n a : ℕ} (hn : 49152 ≤ n) (ha : 0 < a) (hv : 0 < V)
    (h : U = V + 1) (he : 4 * ((a^2 * U) * V) = n.factorial) :
    0.46 * log ((U : ℝ) * V) ≤
      1/3 * log ((U : ℝ) * V) + cost n + 16 + 2 * log a := by
  have hu : 1 < U := by omega
  have hu' : 0 < U := by omega
  have hd : (a^2 * U) * V ∣ n.factorial := he ▸ dvd_mul_left _ 4
  have hdu := (dvd_mul_right _ V).trans hd
  have du := (dvd_mul_left U (a^2)).trans hdu
  have dv := (dvd_mul_left V _).trans hd
  have da : a ∣ n.factorial :=
    (show a ∣ a^2 by rw [sq]; exact dvd_mul_right _ _).trans
      ((dvd_mul_right _ U).trans hdu)
  have hp := sq_paired hn he ha hv h da du dv
  rw [log_mul (by positivity) (by positivity)] at hp ⊢
  by_cases small : log U + log V ≤ 60
  · linarith only [cost_nonneg n, log_natCast_nonneg a, small]
  have le : log V ≤ log U :=
    log_le_log (by positivity) (by exact_mod_cast show V ≤ U from by omega)
  have le' : log U ≤ log 2 + log V := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast show U ≤ 2 * V from by omega)
  have big : 27 ≤ log V := by linarith only [small, le', log_two_lt_d9]
  have v2 : 1 < V := by
    by_contra bad
    have e : V = 1 := by omega
    norm_num [e] at big
  have pos := bound U (by simp) (by omega) hu hv du dv (big.trans le)
  have neg := bound (-(V : ℤ)) (by simp) (by omega) v2 hu' dv du big
  linarith only [hp, pos, neg]

private lemma sq_tangent (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * log n - n + 1 ≤ log n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have pos : 0 < (n : ℝ) := by positivity
    have g := log_le_sub_one_of_pos (div_pos (show 0 < (n : ℝ) + 1 by positivity) pos)
    rw [log_div (by positivity) pos.ne'] at g
    have step := mul_le_mul_of_nonneg_left g pos.le
    rw [mul_sub (n : ℝ) ((_ + 1) / n), mul_div_cancel₀ _ pos.ne', mul_one] at step
    rw [Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (Nat.cast_ne_zero.mpr n.factorial_ne_zero), Nat.cast_succ]
    linarith only [step, ih]

private lemma sq_log_cut : (10.79 : ℝ) < log 49152 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2^156 / 49152^10 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h
  norm_num at h ⊢
  linarith only [h, log_two_gt_d9]

private lemma sq_log_control {x : ℝ} (hx : 49152 ≤ x) :
    log x ≤ x/4096 + 8 := by
  have pos : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x / 2^12 by positivity)
  rw [log_div pos.ne' (by norm_num), log_pow] at h
  norm_num at h
  linarith only [h, log_two_lt_d9]

private lemma sq_split {n a b : ℕ} (hb : Odd b)
    (he : n.factorial = a^2 * (b^2-1)) :
    ∃ U V : ℕ, 0 < V ∧ U = V + 1 ∧ 4 * ((a^2 * U) * V) = n.factorial := by
  obtain ⟨v,hv⟩ := hb
  rw [hv, show (2*v+1)^2 = 4*((v+1)*v)+1 by ring, Nat.add_sub_cancel] at he
  refine ⟨v+1, v, ?_, rfl, ?_⟩
  · by_contra! hc
    simp [show v=0 by omega] at he
    exact n.factorial_ne_zero he
  · rw [he]
    ring

/-- A square shift is impossible at a large index even if its square root
is as large as the index, provided the square multiplier divides the factorial. -/
theorem square_scaled_large (bound : Brocard.FiberCalc.SignedBound) (n a b : ℕ)
    (hn : 49152 ≤ n) (ha : 1 ≤ a) (han : a ≤ n) (hb : Odd b)
    (he : n.factorial = a^2 * (b^2-1)) : False := by
  obtain ⟨U,V,hv,h1,hf⟩ := sq_split hb he
  have h2 : 0 < U := by omega
  have pa : 0 < a := by omega
  have hn' : (49152:ℝ) ≤ n := by exact_mod_cast hn
  have hnlog := sq_log_cut.le.trans (log_le_log (by norm_num) hn')
  have hl := mul_le_mul_of_nonneg_left hnlog (Nat.cast_nonneg n)
  have lo := sq_tangent n (by omega)
  have halog : log a ≤ log n :=
    log_le_log (by positivity) (by exact_mod_cast han)
  have h4 : (n.factorial:ℝ) = 4 * ((a:ℝ)^2 * ((U:ℝ) * V)) := by
    have h4' : n.factorial = 4 * (a^2 * (U * V)) := by rw [← hf]; ring
    exact_mod_cast h4'
  rw [h4, log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
    show (4:ℝ) = 2^2 by norm_num, log_pow, log_pow] at lo
  norm_num only [Nat.cast_ofNat] at lo
  linarith only [lo, halog, hl, hn', log_two_lt_d9, sq_log_control hn', cost_upper n (by omega),
    sq_finish bound hn pa hv h1 hf]

/-- The square family in Krasniqi's reduction. -/
theorem square_large (bound : Brocard.FiberCalc.SignedBound) (n a b : ℕ)
    (hn : 49152 ≤ n) (ha : 1 ≤ a) (ha2 : a^2 ≤ n) (hb : Odd b)
    (he : n.factorial = a^2 * (b^2-1)) : False :=
  square_scaled_large bound n a b hn ha ((Nat.le_self_pow (by decide : 2 ≠ 0) a).trans ha2) hb he

end
end Separation
