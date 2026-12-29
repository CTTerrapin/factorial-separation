module

public import PrimeSmallCore
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace Separation

private theorem fact_eq_factorial (n : ℕ) : PrimeCheck.fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PrimeCheck.fact, Nat.factorial_succ, ih]

/-- Prime displacement for the full finite range. Primality of the exponent is unnecessary. -/
theorem prime_small (n m k p : ℕ) (h8 : 8 ≤ n) (hn : n < 2048)
    (hk : 5 ≤ k) (hp : Nat.Prime p) (hlo : n < 2*p) (hhi : p ≤ n)
    (he : m^k = n.factorial + p ∨ m^k + p = n.factorial) : False := by
  rw [← fact_eq_factorial] at he
  exact PrimeCheck.prime_small_core n m k p h8 hn hk (Nat.prime_def.mp hp) hlo hhi he

end Separation
