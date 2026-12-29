module

public import Conditional
public import Height

@[expose] public section

/-!
Krasniqi's Factorial Separation Conjecture, arXiv:2610.25661, Conjecture 1.1.
The namespace and proposition below match the Formal Conjectures statement.
The project proves the stronger result allowing any natural base, so it does not
need to use the hypothesis on m. That hypothesis is retained for an exact match.
-/
namespace Arxiv.«2610.25661»

set_option linter.unusedVariables false in
theorem factorial_separation (n m k : ℕ) (hn : 8 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| :=
  Separation.of_height Separation.signed_height n m k hn hk

end Arxiv.«2610.25661»
