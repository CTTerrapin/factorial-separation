module

public import Std

@[expose] public section

/-!
Finite check for the prime-displacement case of factorial separation.

The computation uses reduction in the kernel. With F = n!, p > n/2 prime,
and n >= 8, both F ± p are divisible by p. If one is m^k, then p divides
m, so p^5 divides that shifted value for k >= 5. We test both congruences
with a single running factorial residue, starting from p! modulo p^5.
-/
namespace Separation

namespace PrimeCheck

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

/-- The elementary definition of a prime, to keep this calculation in core Lean. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.coprime {p : Nat} (hp : IsPrime p) {a : Nat} (ha : ¬p ∣ a) :
    Nat.Coprime p a := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h | h
  · exact h
  · exact False.elim (ha (Nat.gcd_eq_left_iff_dvd.mp h))

theorem IsPrime.of_pow {p : Nat} (hp : IsPrime p) {m k : Nat} (h : p ∣ m^k) :
    p ∣ m := by
  by_cases h₁ : p ∣ m
  · exact h₁
  have h₂ := (hp.coprime h₁).pow_right k
  have h₃ : p = 1 := (Nat.gcd_eq_left_iff_dvd.mpr h).symm.trans h₂
  exact False.elim ((Nat.ne_of_gt hp.1) h₃)

theorem IsPrime.coprime_fact {p : Nat} (hp : IsPrime p) {n : Nat} (hn : n < p) :
    Nat.Coprime p (fact n) := by
  induction n with
  | zero => exact Nat.coprime_one_right p
  | succ n ih =>
    have hd : ¬p ∣ n+1 := fun h => Nat.not_le_of_gt hn (Nat.le_of_dvd (by omega) h)
    rw [fact]
    exact (hp.coprime hd).mul_right (ih (by omega))

theorem fact_dvd {p n : Nat} (hp : 0 < p) (hn : p ≤ n) : p ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fact]
    by_cases ht : p = n+1
    · rw [ht]
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- If F is the running factorial, F + p ≠ 0 and F ≠ p modulo p^5. -/
def ok (p : Nat) (f : Nat) : Bool :=
  (f+p) % (p^5) != 0 && f % (p^5) != p

def sweep (p : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | r+1, j, f => (j < 8 || ok p f) && sweep p r (j+1) (((j+1)*f) % (p^5))

/-- A prime above 43 is coprime to 43!. The filter is only for speed. -/
def one (p : Nat) : Bool :=
  if p > 43 && Nat.gcd p (fact 43) != 1 then true
  else sweep p (min p (2048-p)) p ((fact p) % (p^5))

def check (lo : Nat) : Nat → Bool
  | 0 => true
  | r+1 => one (lo+r) && check lo r

theorem check_sound {lo r p : Nat} (h : check lo r = true)
    (h₁ : lo ≤ p) (h₂ : p < lo+r) : one p = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [check, Bool.and_eq_true] at h
    by_cases ht : p = lo+r
    · rw [ht]
      exact h.1
    · exact ih h.2 (by omega)

theorem sweep_sound {p n r j : Nat} (h : sweep p r j ((fact j) % (p^5)) = true)
    (h₁ : 8 ≤ n) (h₂ : j ≤ n) (h₃ : n < j+r) :
    (fact n + p) % (p^5) ≠ 0 ∧ (fact n) % (p^5) ≠ p := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    rw [sweep, Bool.and_eq_true] at h
    by_cases ht : j=n
    · subst j
      have hj := h.1
      simpa only [decide_eq_false (Nat.not_lt_of_ge h₁), Bool.false_or, ok,
          Bool.and_eq_true, bne_iff_ne, Nat.mod_add_mod, Nat.mod_mod] using hj
    · have hj := h.2
      rw [Nat.mul_mod_mod, ← show fact (j+1) = (j+1)*fact j from rfl] at hj
      exact ih hj (by omega) (by omega)

theorem one_sound {p n : Nat} (h : one p = true) (hp : IsPrime p)
    (h8 : 8 ≤ n) (hn : n < 2048) (hlo : n < 2*p) (hhi : p ≤ n) :
    (fact n + p) % (p^5) ≠ 0 ∧ (fact n) % (p^5) ≠ p := by
  unfold one at h
  split at h
  · rename_i hbad
    rw [Bool.and_eq_true, bne_iff_ne] at hbad
    exact False.elim (hbad.2 (hp.coprime_fact (of_decide_eq_true hbad.1)))
  · exact sweep_sound h h8 hhi (by omega)

theorem shifted_dvd {p n m k : Nat} (hp : IsPrime p) (hhi : p ≤ n) (hk : 5 ≤ k)
    (he : m^k = fact n + p ∨ m^k + p = fact n) : p^5 ∣ m^k := by
  have hd := fact_dvd (show 0 < p by have := hp.1; omega) hhi
  have hm : p ∣ m^k := by
    rcases he with he | he
    · rw [he]
      exact Nat.dvd_add hd (Nat.dvd_refl p)
    · exact (Nat.dvd_add_iff_left (Nat.dvd_refl p)).mpr (he.symm ▸ hd)
  obtain ⟨z, hz⟩ := hp.of_pow hm
  rw [hz, Nat.mul_pow]
  exact Nat.dvd_trans (Nat.pow_dvd_pow p hk) (Nat.dvd_mul_right _ _)

theorem prime_small_of_check (n m k p : Nat) (h8 : 8 ≤ n) (hn : n < 2048)
    (hk : 5 ≤ k) (hp : IsPrime p) (hlo : n < 2*p) (hhi : p ≤ n)
    (he : m^k = fact n + p ∨ m^k + p = fact n) (hc : one p = true) : False := by
  obtain ⟨ha,hb⟩ := one_sound hc hp h8 hn hlo hhi
  have hm := Nat.mod_eq_zero_of_dvd (shifted_dvd hp hhi hk he)
  rcases he with he | he
  · rw [he] at hm
    exact ha hm
  · apply hb
    have hp5 : p < p^5 := by
      have hpow := Nat.pow_lt_pow_right (a := p) (m := 1) (n := 5) hp.1 (by omega)
      simpa using hpow
    rw [← he, ← Nat.mod_add_mod, hm, Nat.zero_add, Nat.mod_eq_of_lt hp5]


set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem cert₀ : check 5 251 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem cert1 : check 256 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem cert2 : check 512 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem cert3 : check 768 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem cert4 : check 1024 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem cert5 : check 1280 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem cert6 : check 1536 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem cert7 : check 1792 256 = true := by decide +kernel

theorem certified {p : Nat} (hp : 5 ≤ p) (hb : p < 2048) : one p = true := by
  by_cases h₀ : p < 256
  · exact check_sound cert₀ hp h₀
  by_cases h1 : p < 512
  · exact check_sound cert1 (by omega) h1
  by_cases h2 : p < 768
  · exact check_sound cert2 (by omega) h2
  by_cases h3 : p < 1024
  · exact check_sound cert3 (by omega) h3
  by_cases h4 : p < 1280
  · exact check_sound cert4 (by omega) h4
  by_cases h5 : p < 1536
  · exact check_sound cert5 (by omega) h5
  by_cases h6 : p < 1792
  · exact check_sound cert6 (by omega) h6

  exact check_sound cert7 (by omega) hb

theorem prime_small_core (n m k p : Nat) (h8 : 8 ≤ n) (hn : n < 2048)
    (hk : 5 ≤ k) (hp : IsPrime p) (hlo : n < 2*p) (hhi : p ≤ n)
    (he : m^k = fact n + p ∨ m^k + p = fact n) : False := by
  exact prime_small_of_check n m k p h8 hn hk hp hlo hhi he (certified (by omega) (by omega))

end PrimeCheck
end Separation

