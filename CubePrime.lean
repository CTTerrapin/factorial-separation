module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.NthRoot.Defs

/-!
A kernel-checked cubic residue sieve for prime shifts.
For p > 73, each q = 1 (mod 3) below 74 has to see p as a nonzero cube.
For p ≤ 73, n < 146 and integer cube brackets suffice.
-/

@[expose] public section

namespace Separation.CubePrime

private def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && allBelow f k

private theorem lookup {f : ℕ → Bool} {n j : ℕ} (h : allBelow f n = true)
    (hj : j < n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl | rfl
    · exact ih h.2 hl
    · exact h.1

/-- Only the two bracketing comparisons matter for correctness. -/
private def bracket (n : ℕ) : Bool :=
  let f := n.factorial
  let b := Nat.nthRoot.go 1 f 40 (2^(f.log2/3+1))
  decide (b^3 + n < f) && decide (f + n < (b+1)^3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem brackets : allBelow (fun j => bracket (j+8)) 138 = true := by
  decide +kernel

private def cube (p q : ℕ) : Bool := p^(q/3) % q == 1

private def early (r : ℕ) : Bool := cube r 7 && cube r 13 && cube r 19

private def late (p : ℕ) : Bool :=
  decide (73 < p) && Nat.gcd p (Nat.factorial 73) == 1 &&
  cube p 31 && cube p 37 && cube p 43 && cube p 61 && cube p 67 && cube p 73

/-- Sieve first by the classes mod 7·13·19. The other tests are used only
in classes which pass the initial three congruences. -/
private def eliminate (r : ℕ) : Bool :=
  if early r then allBelow (fun j => !(late (r+1729*j))) 76 else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem eliminated : allBelow eliminate 1729 = true := by
  decide +kernel

private theorem test_mod (p q : ℕ) (hd : q ∣ 1729) :
    cube (p % 1729) q = cube p q := by
  have he : p % 1729 ≡ p [MOD q] := Nat.mod_mod_of_dvd p hd
  have he' : (p % 1729)^(q/3) % q = p^(q/3) % q := he.pow _
  unfold cube
  rw [he']

private theorem inconsistent (p : ℕ) (hmax : p < 131072)
    (ha : early p = true) (hb : late p = true) : False := by
  have h := lookup eliminated (Nat.mod_lt p (by decide : 0 < 1729))
  have he : early (p % 1729) = true := by
    unfold early
    rw [test_mod p 7 (by decide), test_mod p 13 (by decide), test_mod p 19 (by decide)]
    exact ha
  simp only [eliminate, he, ite_true] at h
  have h' := lookup h (show p / 1729 < 76 by omega)
  simp only [Nat.mod_add_div, hb, Bool.not_true, Bool.false_eq_true] at h'

private theorem prime_test (n m p q : ℕ) (hp : p.Prime) (hpq : q < p)
    (hhi : p ≤ n) (he : m^3 = n.factorial + p ∨ m^3 + p = n.factorial)
    (hq : q.Prime) (hmod : 3 * (q / 3) = q - 1) : cube p q = true := by
  let : Fact q.Prime := ⟨hq⟩
  have facq : (n.factorial : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr
      (Nat.dvd_factorial hq.pos (Nat.le_trans hpq.le hhi))
  obtain ⟨x, hx⟩ : ∃ x : ZMod q, (p : ZMod q) = x^3 := by
    rcases he with he | he
    · have hsq := congrArg (fun k : ℕ => (k : ZMod q)) he
      simp only [Nat.cast_pow, Nat.cast_add, facq, zero_add] at hsq
      exact ⟨m, hsq.symm⟩
    · have hsq := congrArg (fun k : ℕ => (k : ZMod q)) he
      simp only [Nat.cast_pow, Nat.cast_add, facq] at hsq
      refine ⟨-(m : ZMod q), ?_⟩
      rw [show (-(m : ZMod q))^3 = -((m : ZMod q)^3) by ring]
      exact eq_neg_of_add_eq_zero_right hsq
  have hnz : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 3 ≠ 0)] at hx
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hx
    exact (hp.eq_one_or_self_of_dvd _ hd).elim hq.ne_one hpq.ne
  have hh : (p : ZMod q)^(q/3) = 1 := by
    rw [hx, ← pow_mul, hmod]
    exact ZMod.pow_card_sub_one_eq_one hnz
  have hh' : p^(q/3) % q = 1 % q :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_pow, Nat.cast_one, hh])
  rw [Nat.mod_eq_of_lt hq.one_lt] at hh'
  exact beq_iff_eq.mpr hh'

private theorem by_brackets (n m p : ℕ) (hn : 8 ≤ n) (hb : n < 146) (hhi : p ≤ n)
    (he : m^3 = n.factorial + p ∨ m^3 + p = n.factorial) : False := by
  have h := lookup brackets (show n-8 < 138 by omega)
  rw [Nat.sub_add_cancel hn] at h
  let b := Nat.nthRoot.go 1 n.factorial 40 (2^(n.factorial.log2/3+1))
  change (decide (b^3 + n < n.factorial) && decide (n.factorial+n < (b+1)^3)) = true at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases le_or_gt m b with hm | hm
  · have := Nat.pow_le_pow_left hm 3
    omega
  · have := Nat.pow_le_pow_left (show b+1 ≤ m by omega) 3
    omega

end Separation.CubePrime

namespace Separation
open CubePrime

/-- No cubic power occurs at either prime shift in this range. -/
theorem cube_prime_small (n m p : ℕ) (hn : 8 ≤ n) (hmax : n < 131072) (hp : Nat.Prime p)
    (hlo : n < 2*p) (hhi : p ≤ n)
    (he : m^3 = n.factorial + p ∨ m^3 + p = n.factorial) : False := by
  by_cases h : p ≤ 73
  · exact by_brackets n m p hn (by omega) hhi he
  have ht := prime_test n m p
  have one : Nat.gcd p (Nat.factorial 73) = 1 :=
    hp.coprime_factorial_of_lt (by omega)
  apply inconsistent p (by omega)
  · simp only [early, Bool.and_eq_true]
    exact ⟨⟨ht 7 hp (by omega) hhi he (by decide) (by decide),
      ht 13 hp (by omega) hhi he (by decide) (by decide)⟩,
      ht 19 hp (by omega) hhi he (by decide) (by decide)⟩
  · simp only [late, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨by omega, one⟩, ht 31 hp (by omega) hhi he (by decide) (by decide)⟩,
      ht 37 hp (by omega) hhi he (by decide) (by decide)⟩,
      ht 43 hp (by omega) hhi he (by decide) (by decide)⟩,
      ht 61 hp (by omega) hhi he (by decide) (by decide)⟩,
      ht 67 hp (by omega) hhi he (by decide) (by decide)⟩,
      ht 73 hp (by omega) hhi he (by decide) (by decide)⟩

end Separation
