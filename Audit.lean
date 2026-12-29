module

public import RegistrySolution

@[expose] public section
open Arxiv.«2610.25661»

-- The expected proposition is restated using fully qualified operations.
example : ∀ n m k : Nat, 8 ≤ n → 2 ≤ m → 2 ≤ k →
    (n : Int) < |(Nat.factorial n : Int) - (m : Int)^k| :=
  factorial_separation

#check factorial_separation
#check Separation.signed_height
#check Separation.brocard_pairs
#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms Separation.signed_height
#print axioms Separation.of_height
#print axioms factorial_separation
#print axioms Separation.brocard_pairs

-- Sharpness of the starting index.
example : Nat.factorial 7 + 1 = 71 ^ 2 := by decide +kernel

-- Check both public entry points and their dependency axioms.
#check FactorialSeparation.separation
#check FactorialSeparation.brocard_pairs
#print axioms FactorialSeparation.separation
#print axioms FactorialSeparation.brocard_pairs
