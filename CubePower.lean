module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Cubes separated from n! by a cube. We bound the part of n! supported
on 3 and on primes congruent to 2 modulo 3, using the factorization of
a sum or difference of cubes. Blocks of length at most 2069 suffice. -/

namespace Separation
namespace Cubic

private theorem no_root {p : ℕ} (hp : p.Prime) (hr : p % 3 = 2) (x : ZMod p) :
    x^2 + x + 1 ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro hx
  have h3 : x^3 = 1 := by
    calc
      _ = (x - 1) * (x^2 + x + 1) + 1 := by ring
      _ = _ := by rw [hx]; ring
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at h3
  have hp1 := ZMod.pow_card_sub_one_eq_one hx0
  rw [show p-1 = 3*(p/3)+1 by omega, pow_succ, pow_mul, h3, one_pow, one_mul] at hp1
  rw [hp1] at hx
  have hdp : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by norm_num at hx ⊢; exact hx)
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdp
  omega

/-- The quadratic factor q has no prime divisors congruent to 2 modulo 3,
and is never divisible by 9. -/
private theorem quadratic {t q : ℕ}
    (he : q = t^2 + 3*t + 3 ∨ q + 3*t = t^2 + 3) :
    t^2 ≤ 4*q ∧ ¬ 9 ∣ q ∧ ∀ p : ℕ, p.Prime → p%3 = 2 → ¬ p ∣ q := by
  have hroot (p : ℕ) (hd : p ∣ q) : ∃ x : ZMod p, x^2 + x + 1 = 0 := by
    have hq := (ZMod.natCast_eq_zero_iff q p).mpr hd
    rcases he with he | he
    · refine ⟨(t : ZMod p) + 1, ?_⟩
      rw [← hq, he]
      push_cast
      ring
    · refine ⟨1 - (t : ZMod p), ?_⟩
      have hj := congrArg (fun x : ℕ => (x : ZMod p)) he
      push_cast at hj
      rw [hq, zero_add] at hj
      calc
        _ = (t : ZMod p)^2 + 3 - 3*t := by ring
        _ = 0 := by rw [hj, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · rcases he with he | he
    · omega
    · nlinarith [sq_nonneg ((t : ℤ) - 2)]
  · intro h
    obtain ⟨x, hx⟩ := hroot 9 h
    exact (show ∀ z : ZMod 9, z^2 + z + 1 ≠ 0 by decide) x hx
  · intro p hp hr h
    obtain ⟨x, hx⟩ := hroot p h
    exact no_root hp hr x hx

private theorem decompose {n m a : ℕ} (ha : 1 ≤ a) (ha2 : a^3 ≤ n)
    (he : m^3 = n.factorial + a^3 ∨ m^3 + a^3 = n.factorial) :
    ∃ t q : ℕ, n.factorial = a^3*t*q ∧ (q = t^2 + 3*t + 3 ∨ q + 3*t = t^2 + 3) := by
  have hd : a^3 ∣ n.factorial := Nat.dvd_factorial (Nat.pow_pos ha) ha2
  have hm : a^3 ∣ m^3 := by
    rcases he with h | h
    · rw [h]
      exact Nat.dvd_add hd (dvd_refl _)
    · exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr (h ▸ hd)
  obtain ⟨b, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp hm
  rcases he with h | h
  · cases b with
    | zero =>
      have := Nat.factorial_pos n
      simp only [mul_zero, zero_pow (by decide : 3 ≠ 0)] at h
      omega
    | succ b =>
      refine ⟨b, b^2 + 3*b + 3, ?_, Or.inl rfl⟩
      apply Nat.add_right_cancel (m := a^3)
      rw [← h]
      ring
  · have hb : b ≤ b^2 + 1 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) b]
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hb
    refine ⟨b+1, q, ?_, Or.inr (by nlinarith only [hq])⟩
    rw [← h]
    calc
      _ = a^3*(b+1)*(b^2+1) - a^3*(b+1)*b := by
        rw [Nat.eq_sub_of_add_eq (show (a*b)^3 + a^3 + a^3*(b+1)*b =
          a^3*(b+1)*(b^2+1) by ring)]
      _ = _ := by rw [hq, Nat.mul_add, Nat.add_sub_cancel_left]


private def checkPrime (p : ℕ) : Bool :=
  decide (p = 3 ∨ (p%3 = 2 ∧ 2 ≤ p ∧ ∀ d ≤ Nat.sqrt p, 2 ≤ d → p % d ≠ 0))

private def pack : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: ps => p^e * pack ps

private theorem pack_coprime {y : ℕ} (h3 : ¬3 ∣ y)
    (hy : ∀ p : ℕ, p.Prime → p%3 = 2 → ¬ p ∣ y)
    (ps : List (ℕ × ℕ)) (h : ps.all (fun pe => checkPrime pe.1) = true) :
    Nat.Coprime (pack ps) y := by
  induction ps with
  | nil => exact Nat.coprime_one_left _
  | cons pe ps ih =>
    obtain ⟨p,e⟩ := pe
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hc : p.Coprime y := by
      have hp := of_decide_eq_true h.1
      rcases hp with hp | ⟨hr,hp,hm⟩
      · rw [hp]
        exact Nat.prime_three.coprime_iff_not_dvd.mpr h3
      · have hp' : p.Prime := Nat.prime_def_le_sqrt.mpr
          ⟨hp, fun d hd hd' hdp => hm d hd' hd (Nat.dvd_iff_mod_eq_zero.mp hdp)⟩
        exact hp'.coprime_iff_not_dvd.mpr (hy p hp' hr)
    exact (hc.pow_left e).mul_left (ih h.2)

/-- Any divisor c of the permitted part of the factorial obeys this upper bound. -/
private theorem upper {n m a : ℕ} (ha : 1 ≤ a) (ha2 : a^3 ≤ n)
    (he : m^3 = n.factorial + a^3 ∨ m^3 + a^3 = n.factorial)
    (ps : List (ℕ × ℕ)) (h : ps.all (fun pe => checkPrime pe.1) = true)
    {c r : ℕ} (hc : c ∣ (pack ps)^r) (hf : c ∣ n.factorial) :
    c^3 ≤ 108*n^2*n.factorial := by
  obtain ⟨t,q,hf',hq⟩ := decompose ha ha2 he
  obtain ⟨ht,h9,hy⟩ := quadratic hq
  obtain ⟨y, h3, hq', hyd⟩ : ∃ y : ℕ, ¬3 ∣ y ∧ q ∣ 3*y ∧ y ∣ q := by
    by_cases hq3 : 3 ∣ q
    · obtain ⟨y, rfl⟩ := hq3
      exact ⟨y, fun h => h9 (Nat.mul_dvd_mul_left 3 h), dvd_refl _, Nat.dvd_mul_left _ _⟩
    · exact ⟨q, hq3, Nat.dvd_mul_left _ _, dvd_refl _⟩
  have hcop := pack_coprime h3 (fun p hp hr hpy => hy p hp hr (hpy.trans hyd)) ps h
  have hd : c ∣ a^3*t*3 := by
    apply (Nat.Coprime.of_dvd_left hc (hcop.pow_left r)).dvd_of_dvd_mul_right (n := y)
    rw [mul_assoc]
    rw [hf'] at hf
    exact hf.trans (Nat.mul_dvd_mul_left _ hq')
  have htp : 0 < t := by
    by_contra! hz
    have hp := Nat.factorial_pos n
    rw [hf', show t = 0 by omega, mul_zero, zero_mul] at hp
    omega
  have hlt := Nat.le_of_dvd (by positivity : 0 < a^3*t*3) hd
  calc
    c^3 ≤ (a^3*t*3)^3 := Nat.pow_le_pow_left hlt 3
    _ = 27*(a^3)^2*(a^3*t)*t^2 := by ring
    _ ≤ 27*(a^3)^2*(a^3*t)*(4*q) := Nat.mul_le_mul_left _ ht
    _ = 108*(a^3)^2*n.factorial := by rw [hf']; ring
    _ ≤ 108*n^2*n.factorial := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha2 2))

/-- The permitted part of 2069!, in prime power form. The proof checks
only the prime condition and the divisibilities actually used below. -/
private def powers : List (ℕ × ℕ) :=
  [(2,2065), (3,1029), (5,514), (11,206), (17,128), (23,92), (29,73), (41,51), (47,44),
   (53,39), (59,35), (71,29), (83,24), (89,23), (101,20), (107,19), (113,18), (131,15),
   (137,15), (149,13), (167,12), (173,11), (179,11), (191,10), (197,10), (227,9), (233,8),
   (239,8), (251,8), (257,8), (263,7), (269,7), (281,7), (293,7), (311,6), (317,6),
   (347,5), (353,5), (359,5), (383,5), (389,5), (401,5), (419,4), (431,4), (443,4),
   (449,4), (461,4), (467,4), (479,4), (491,4), (503,4), (509,4), (521,3), (557,3),
   (563,3), (569,3), (587,3), (593,3), (599,3), (617,3), (641,3), (647,3), (653,3),
   (659,3), (677,3), (683,3), (701,2), (719,2), (743,2), (761,2), (773,2), (797,2),
   (809,2), (821,2), (827,2), (839,2), (857,2), (863,2), (881,2), (887,2), (911,2),
   (929,2), (941,2), (947,2), (953,2), (971,2), (977,2), (983,2), (1013,2), (1019,2),
   (1031,2), (1049,1), (1061,1), (1091,1), (1097,1), (1103,1), (1109,1), (1151,1), (1163,1),
   (1181,1), (1187,1), (1193,1), (1217,1), (1223,1), (1229,1), (1259,1), (1277,1), (1283,1),
   (1289,1), (1301,1), (1307,1), (1319,1), (1361,1), (1367,1), (1373,1), (1409,1), (1427,1),
   (1433,1), (1439,1), (1451,1), (1481,1), (1487,1), (1493,1), (1499,1), (1511,1), (1523,1),
   (1553,1), (1559,1), (1571,1), (1583,1), (1601,1), (1607,1), (1613,1), (1619,1), (1637,1),
   (1667,1), (1697,1), (1709,1), (1721,1), (1733,1), (1787,1), (1811,1), (1823,1), (1847,1),
   (1871,1), (1877,1), (1889,1), (1901,1), (1907,1), (1913,1), (1931,1), (1949,1), (1973,1),
   (1979,1), (1997,1), (2003,1), (2027,1), (2039,1), (2063,1), (2069,1)]

set_option maxHeartbeats 2000000 in
private theorem powers_checked : powers.all (fun pe => checkPrime pe.1) = true := by
  decide +kernel


private def part (b : ℕ) := Nat.gcd (pack powers) b.factorial

private def Bound (n : ℕ) : Prop :=
  ∀ c r : ℕ, c ∣ (pack powers)^r → c ∣ n.factorial → c^3 ≤ 108*n^2*n.factorial

private theorem short_interval {n : ℕ} (b u : ℕ) (hl : b ≤ n) (hu : n ≤ u)
    (h : 108*u^2*u.factorial < (part b)^3) (bound : Bound n) : False := by
  have h1 : part b ∣ (pack powers)^1 := by rw [pow_one]; exact Nat.gcd_dvd_left _ _
  have h2 : part b ∣ n.factorial :=
    (Nat.gcd_dvd_right _ _).trans (Nat.factorial_dvd_factorial hl)
  apply (not_lt_of_ge (bound _ 1 h1 h2))
  exact lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left 108 (Nat.pow_le_pow_left hu 2)) (Nat.factorial_le hu)) h

private theorem block_dvd (b r : ℕ) : (part b)^r ∣ (b*r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_dvd_mul ih (Nat.gcd_dvd_right (pack powers) b.factorial)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- An interval certificate for b-element blocks. For r = ⌊n/b⌋,
the factorial contains at least r copies of b!, and n < b(r+1). -/
private theorem block_interval {n : ℕ} (b u k : ℕ) (hb : 0 < b) (hu' : 0 < u)
    (hl : k*b ≤ n) (hu : n ≤ u)
    (h : u^b ≤ (part b)^3 ∧ 108*u^2*u^(b*(k+1)) < ((part b)^3)^k)
    (bound : Bound n) : False := by
  have hstep (r : ℕ) (hr : k ≤ r) : 108*u^2*u^(b*(r+1)) < ((part b)^3)^r := by
    induction r, hr using Nat.le_induction with
    | base => exact h.2
    | succ r _ ih =>
      rw [Nat.mul_succ b (r+1), pow_add, ← mul_assoc, pow_succ ((part b)^3) r]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (Nat.pow_pos hu'))
        (Nat.mul_le_mul_left _ h.1)
  let r := n/b
  have h1 : (part b)^r ∣ (pack powers)^r := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) _
  have h2 : (part b)^r ∣ n.factorial :=
    (block_dvd b r).trans (Nat.factorial_dvd_factorial (Nat.mul_div_le _ _))
  apply (not_lt_of_ge (bound _ r h1 h2))
  have hfac : n.factorial ≤ u^(b*(r+1)) := calc
    _ ≤ n^n := Nat.factorial_le_pow n
    _ ≤ u^n := Nat.pow_le_pow_left hu n
    _ ≤ _ := Nat.pow_le_pow_right hu' (Nat.lt_mul_div_succ n hb).le
  have hlt := hstep r ((Nat.le_div_iff_mul_le hb).mpr hl)
  rw [← pow_mul, mul_comm 3 r, pow_mul (part b) r 3] at hlt
  exact lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left 108 (Nat.pow_le_pow_left hu 2)) hfac) hlt

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem no_bound {n : ℕ} (hn : 8 ≤ n) (hmax : n < 131072)
    (bound : Bound n) : False := by
  by_cases h10 : n ≤ 10
  · exact short_interval 8 10 (by omega) h10 (by decide +kernel) bound
  by_cases h17 : n ≤ 17
  · exact short_interval 11 17 (by omega) h17 (by decide +kernel) bound
  by_cases h31 : n ≤ 31
  · exact short_interval 18 31 (by omega) h31 (by decide +kernel) bound
  by_cases h56 : n ≤ 56
  · exact short_interval 32 56 (by omega) h56 (by decide +kernel) bound
  by_cases h102 : n ≤ 102
  · exact short_interval 57 102 (by omega) h102 (by decide +kernel) bound
  by_cases h182 : n ≤ 182
  · exact short_interval 103 182 (by omega) h182 (by decide +kernel) bound
  by_cases h324 : n ≤ 324
  · exact short_interval 183 324 (by omega) h324 (by decide +kernel) bound
  by_cases h574 : n ≤ 574
  · exact short_interval 325 574 (by omega) h574 (by decide +kernel) bound
  by_cases h725 : n ≤ 725
  · exact block_interval 142 725 4 (by decide) (by decide) (by omega) h725
      (by decide +kernel) bound
  by_cases h1030 : n ≤ 1030
  · exact block_interval 180 1030 4 (by decide) (by decide) (by omega) h1030
      (by decide +kernel) bound
  by_cases h1509 : n ≤ 1509
  · exact block_interval 257 1509 4 (by decide) (by decide) (by omega) h1509
      (by decide +kernel) bound
  by_cases h2677 : n ≤ 2677
  · exact block_interval 300 2677 5 (by decide) (by decide) (by omega) h2677
      (by decide +kernel) bound
  by_cases h5533 : n ≤ 5533
  · exact block_interval 535 5533 5 (by decide) (by decide) (by omega) h5533
      (by decide +kernel) bound
  by_cases h13447 : n ≤ 13447
  · exact block_interval 913 13447 6 (by decide) (by decide) (by omega) h13447
      (by decide +kernel) bound
  by_cases h44535 : n ≤ 44535
  · exact block_interval 1921 44535 7 (by decide) (by decide) (by omega) h44535
      (by decide +kernel) bound
  exact block_interval 2069 131071 21 (by decide) (by decide) (by omega) (by omega)
      (by decide +kernel) bound

end Cubic

open Cubic in
/-- Neither sign of a cubic displacement bounded by n can give a cube
throughout the finite range. -/
theorem cube_power_small (n m a : ℕ) (hn : 8 ≤ n) (hmax : n < 131072)
    (ha : 1 ≤ a) (ha2 : a^3 ≤ n)
    (he : m^3 = n.factorial + a^3 ∨ m^3 + a^3 = n.factorial) : False := by
  apply no_bound hn hmax
  intro c r hc hf
  exact upper ha ha2 he powers powers_checked hc hf

end Separation
