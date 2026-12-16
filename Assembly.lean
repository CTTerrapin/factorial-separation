module

public import Shift
public import SquareLocal
public import SquareLarge
public import CubePrime
public import CubeLarge
public import PrimeLarge
public import PrimeSmall
public import HighSmall

@[expose] public section

/-! Join the local classifications, analytic bounds and finite verifications.
The two larger certificates and the spectral input are supplied in Solution. -/
namespace Separation

def SmallSquares : Prop := ∀ n m : ℕ, 8 ≤ n → n < 49152 →
    m^2 + n*n < n.factorial ∨ n.factorial + n*n < m^2

def SmallCubePowers : Prop := ∀ n m a : ℕ, 8 ≤ n → n < 131072 →
    1 ≤ a → a^3 ≤ n → (m^3 = n.factorial + a^3 ∨ m^3 + a^3 = n.factorial) → False

theorem assemblage (height : Brocard.FiberCalc.SignedBound)
    (squares : SmallSquares) (cubes : SmallCubePowers)
    (n m k : ℕ) (hn : 8 ≤ n) (hk : 2 ≤ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ)^k| := by
  obtain ⟨q, hq, d, hd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  let b := m ^ d
  have repr : (m : ℤ)^k = (b : ℤ)^q := by
    rw [hd, Nat.mul_comm q d, pow_mul, ← Nat.cast_pow]
  rw [repr]
  by_contra! h
  have hq2 := hq.two_le
  have cases := shift_form n b q hn hq2 (ne_pow_fac n b q hn hq2) h
  by_cases eq2 : q = 2
  · subst q
    rcases cases with ⟨p,hp,hlo,hhi,he⟩ | ⟨a,ha,ha2,he⟩
    · exact square_prime n b p hn hp hlo hhi he
    · rcases lt_or_ge n 49152 with hs | hl
      · have : n ≤ n*n := Nat.le_mul_of_pos_right n (by omega)
        have := squares n b hn hs
        omega
      obtain ⟨c,hc,hh⟩ := square_factor n b a hn ha ha2 he
      exact square_large height n a c hl ha ha2 hc hh
  by_cases eq3 : q = 3
  · subst q
    rcases cases with ⟨p,hp,hlo,hhi,he⟩ | ⟨a,ha,ha3,he⟩
    · rcases lt_or_ge n 131072 with hs | hl
      · exact cube_prime_small n b p hn hs hp hlo hhi he
      exact cube_large height n b p hl hp.pos hhi he
    · rcases lt_or_ge n 131072 with hs | hl
      · exact cubes n b a hn hs ha ha3 he
      exact cube_large height n b (a^3) hl (Nat.pow_pos ha) ha3 he
  have hq5 : 5 ≤ q := by
    have : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hq
    omega
  rcases cases with ⟨p,hp,hlo,hhi,he⟩ | ⟨a,ha,haq,he⟩
  · rcases lt_or_ge n 2048 with hs | hl
    · exact prime_small n b q p hn hs hq5 hp hlo hhi he
    exact power_large height n b q p hl hq5 hp.pos hhi he
  · rcases lt_or_ge n 2048 with hs | hl
    · exact power_small n b q a hn hs hq5 hq ha haq he
    exact power_large height n b q (a^q) hl hq5 (Nat.pow_pos ha) haq he

end Separation
