module

public import Reduction
public import SquareSmall

@[expose] public section

namespace Separation

/-- Factorial separation, using just the signed height estimate. -/
theorem of_height (height : Brocard.FiberCalc.SignedBound)
    (n m k : ℕ) (hn : 8 ≤ n) (hk : 2 ≤ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ)^k| :=
  reduce_to_brackets height square_small n m k hn hk

end Separation
