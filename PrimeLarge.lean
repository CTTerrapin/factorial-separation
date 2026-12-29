module

public import Brocard.Sharp

@[expose] public section

/-! An arbitrary displacement of size at most n, for k ≥ 5. The period-12 weight argument and the elementary
factorial log estimate are adapted from Brocard/Sharp.lean and Brocard/End.lean,
Alex Berish, under the upstream Apache-2.0 licence. -/

namespace Separation

open Finset Real Brocard.Kernel Brocard.FiberCalc
noncomputable section

/-- The worst normalized paired return on a positive multiplicity at least
five occurs at multiplicity five. -/
private lemma pow_return (j : ℕ) (hj : 5 ≤ j) :
    (61:ℝ)/150 * j ≤ award 0 j + award j 0 := by
  rcases lt_or_ge j 12 with h | h
  · interval_cases j <;> norm_num [award, min_def]
  · have a := paired_large _ h
    linarith only [a, Nat.cast_nonneg (α := ℝ) j]

private lemma uniform_loss (j : ℕ) :
    0.46 * j ≤ award 0 j + award j 0 + 2 := by
  rcases lt_or_ge j 12 with h | h
  · interval_cases j <;> norm_num [award, min_def]
  · linarith only [paired_large _ h]

private lemma factorial_order {n q : ℕ} (hn : 2048 ≤ n) (hq : q.Prime) :
    12 ≤ n.factorial.factorization q ∨ n.factorial.factorization q = n/q := by
  by_cases h : 12 ≤ n / q
  · left
    have lo : (q*(n/q)).factorial.factorization q ≤ n.factorial.factorization q :=
      (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_dvd_factorial (Nat.mul_div_le n q)) q
    rw [Nat.factorization_factorial_mul hq] at lo
    omega
  · right
    have h' : n < 12 * q := (Nat.div_lt_iff_lt_mul hq.pos).mp (by omega)
    have q12 : 12 ≤ q := by omega
    have h2 : n < q^2 := by nlinarith only [h', Nat.mul_le_mul_right q q12]
    have hl : Nat.log q n < 2 := Nat.log_lt_of_lt_pow (by omega) h2
    rw [Nat.factorization_factorial hq hl]
    have single : Ico 1 2 = ({1}:Finset ℕ) := by decide
    simp [single]

private lemma power_atom {n a X Y m k q : ℕ}
    (hn : 2048 ≤ n) (hk : 5 ≤ k) (ha : 0 < a) (hq : q.Prime)
    (hx : 0 < X) (hy : 0 < Y)
    (rel : X = Y + 1 ∨ Y = X + 1)
    (hX : n.factorial = a * X) (hY : m^k = a * Y) :
    0.46 * (X.factorization q : ℝ) + (61:ℝ)/150 * Y.factorization q ≤
      award (X.factorization q) (Y.factorization q) +
      award (Y.factorization q) (X.factorization q) +
      W (n/q) + 2 * (a.factorization q : ℝ) := by
  have sep : X.factorization q = 0 ∨ Y.factorization q = 0 := by
    rcases rel with h | h
    · exact atom_or h q hq
    · exact (atom_or h q hq).symm
  have w := W_nonneg (n/q)
  by_cases hd : q ∣ a
  · have coeff : (1:ℝ) ≤ a.factorization q := by
      exact_mod_cast show 1 ≤ a.factorization q from hq.factorization_pos_of_dvd ha.ne' hd
    rcases sep with hz | hz
    · rw [hz, Nat.cast_zero]
      linarith only [uniform_loss (Y.factorization q), w, coeff,
        Nat.cast_nonneg (α := ℝ) (Y.factorization q)]
    · rw [hz, Nat.cast_zero]
      linarith only [uniform_loss (X.factorization q), w, coeff]
  have z := Nat.factorization_eq_zero_of_not_dvd hd
  rw [z, Nat.cast_zero, mul_zero, add_zero]
  rcases sep.symm with hz | hz
  · have heq : n.factorial.factorization q = X.factorization q := by
      rw [hX, Nat.factorization_mul ha.ne' hx.ne', Finsupp.add_apply, z, zero_add]
    have cut := factorial_order hn hq
    rw [heq] at cut
    have h := pointwise (x := X.factorization q) (t := 0) (d := n/q)
      (.inr rfl) (by simpa using cut)
    simpa [hz] using h
  · have heq : Y.factorization q = k * m.factorization q := by
      have he := congrArg (fun t : ℕ => t.factorization q) hY
      simp only [Nat.factorization_pow, Nat.factorization_mul ha.ne' hy.ne',
        Finsupp.add_apply, z, zero_add, Finsupp.smul_apply, smul_eq_mul] at he
      exact he.symm
    rw [hz, Nat.cast_zero, mul_zero, zero_add]
    by_cases hmq : m.factorization q = 0
    · simpa [heq, hmq, award] using w
    · have lo : 5 ≤ Y.factorization q := by
        rw [heq]
        exact hk.trans (Nat.le_mul_of_pos_right k (by omega))
      exact le_trans (pow_return _ lo) (le_add_of_nonneg_right w)

/-- SignedBound allows arbitrary ranges covering both arguments. We enlarge
the range for Y, even though Y need not divide n!. -/
private lemma cost_cover {n N : ℕ} (h : n ≤ N) :
    ∑ q ∈ (range (N + 1)).filter Nat.Prime, W (n/q) * log q ≤ cost n := by
  refine le_trans (le_of_eq ?_) (prime_le_cost n)
  symm
  apply sum_subset
  · intro q hq
    obtain ⟨hr, pr⟩ := mem_filter.mp hq
    have hq := mem_range.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), pr⟩
  · intro q hq hno
    have lt : n < q := by
      by_contra! hbad
      exact hno (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hq).2⟩)
    rw [Nat.div_eq_of_lt lt]
    norm_num [W]

private lemma power_pair {n N a X Y m k : ℕ}
    (hn : 2048 ≤ n) (hk : 5 ≤ k) (ha : 0 < a) (hN : n ≤ N)
    (hx : 0 < X) (hy : 0 < Y)
    (rel : X = Y + 1 ∨ Y = X + 1)
    (hX : n.factorial = a * X) (hY : m^k = a * Y)
    (dx : X ∣ N.factorial) (dy : Y ∣ N.factorial) (dp : a ∣ N.factorial) :
    0.46 * log X + 61/150 * log Y ≤
      total N X Y + total N Y X + cost n + 2 * log a := by
  rw [log_on_range dx, log_on_range dy, log_on_range dp]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (cost_cover hN)) le_rfl)
  simp only [total, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have h := power_atom hn hk ha (mem_filter.mp hq).2 hx hy rel hX hY
  linarith only [mul_le_mul_of_nonneg_right h (log_natCast_nonneg q)]

private lemma prime_factorial_lb (n : ℕ) (hn : 1 ≤ n) :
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

private lemma log_limits {x : ℝ} (hx : 2048 ≤ x) :
    7.62 ≤ log x ∧ log x ≤ x / 1024 + 6 := by
  constructor
  · refine le_trans ?_ (log_le_log (by norm_num) hx)
    rw [show (2048 : ℝ) = 2^11 by norm_num, log_pow]
    norm_num
    linarith only [log_two_gt_d9]
  · have pos : 0 < x := by linarith
    have h := log_le_sub_one_of_pos (show 0 < x / 2^10 by positivity)
    rw [log_div pos.ne' (by norm_num), log_pow] at h
    norm_num at h
    linarith only [h, log_two_lt_d9]

private lemma signed_both (bound : SignedBound) {N U V : ℕ}
    (hu : 1 < U) (hv : 1 < V)
    (du : U ∣ N.factorial) (dv : V ∣ N.factorial)
    (lu : 27 ≤ log U) (lv : 27 ≤ log V) (h : U = V + 1) :
    total N U V + total N V U ≤ 1/3 * log U + 1/3 * log V + 10 := by
  have pos := bound U (by simp) (by omega) hu (by omega) du dv lu
  have neg := bound (-(V : ℤ)) (by simp) (by omega) hv (by omega) dv du lv
  linarith only [pos, neg]

/-- Exclude all displacements of size 1 through n at exponents at least 5. -/
theorem power_large (bound : Brocard.FiberCalc.SignedBound) (n m k a : ℕ)
    (hn : 2048 ≤ n) (hk : 5 ≤ k) (ha : 1 ≤ a) (ha2 : a ≤ n)
    (he : m^k = n.factorial + a ∨ m^k + a = n.factorial) : False := by
  obtain ⟨X,hX⟩ := Nat.dvd_factorial ha ha2
  have hx : 0 < X := by
    by_contra! h
    exact n.factorial_ne_zero (by simpa [show X = 0 by omega] using hX)
  have hf := prime_factorial_lb n (by omega)
  have pos : 0 < a := ha
  rw [hX, Nat.cast_mul, log_mul (by positivity) (by positivity)] at hf
  have nr : (2048:ℝ) ≤ n := by exact_mod_cast hn
  have ⟨ll,lu⟩ := log_limits nr
  have lln := mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg n)
  have lp : log a ≤ log n := log_le_log (by positivity) (by exact_mod_cast ha2)
  have lx : 28 ≤ log X := by linarith only [hf, nr, lu, lln, lp]
  have x2 : 1 < X := by
    by_contra! h
    norm_num [show X = 1 by omega] at lx
  have dpow : a ∣ m^k := by
    have df : a ∣ n.factorial := ⟨X, hX⟩
    rcases he with e | e
    · rw [e]
      exact dvd_add df (dvd_refl _)
    · exact (Nat.dvd_add_left (dvd_refl a)).mp (e.symm ▸ df)
  obtain ⟨Y,hY⟩ := dpow
  have rel : X = Y + 1 ∨ Y = X + 1 := by
    rcases he with e | e
    · right
      apply Nat.eq_of_mul_eq_mul_left ha
      rw [← hY, mul_add, ← hX, mul_one, e]
    · left
      apply Nat.eq_of_mul_eq_mul_left ha
      rw [← hX, mul_add, ← hY, mul_one, e]
  have hy : 0 < Y := by omega
  have le : log X ≤ log 2 + log Y := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast show X ≤ 2 * Y from by omega)
  have ly : 27 ≤ log Y := by linarith only [le, lx, log_two_lt_d9]
  have y2 : 1 < Y := by
    by_contra! h
    norm_num [show Y = 1 by omega] at ly
  let N := n + X + Y
  have hN : n ≤ N := by dsimp [N]; omega
  have dx : X ∣ N.factorial := Nat.dvd_factorial hx (by dsimp [N]; omega)
  have dy : Y ∣ N.factorial := Nat.dvd_factorial hy (by dsimp [N]; omega)
  have dp : a ∣ N.factorial := Nat.dvd_factorial ha (ha2.trans hN)
  have low := power_pair hn hk ha hN hx hy rel hX hY dx dy dp
  have lx' : 27 ≤ log X := by linarith only [lx]
  have upper : total N X Y + total N Y X ≤ 1/3 * log X + 1/3 * log Y + 10 := by
    rcases rel with e | e
    · exact signed_both bound x2 y2 dx dy lx' ly e
    · linarith only [signed_both bound y2 x2 dy dx ly lx' e]
  linarith only [low, upper, le, log_two_lt_d9, hf, nr, lu, lln, lp, cost_upper n hn]

theorem prime_large (bound : Brocard.FiberCalc.SignedBound) (n m k p : ℕ)
    (hn : 2048 ≤ n) (hk : 5 ≤ k) (hp : Nat.Prime p)
    (_hlo : n < 2*p) (hhi : p ≤ n)
    (he : m^k = n.factorial + p ∨ m^k + p = n.factorial) : False :=
  power_large bound n m k p hn hk hp.pos hhi he

end
end Separation
