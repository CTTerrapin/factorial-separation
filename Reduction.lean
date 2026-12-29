module

public import Assembly
public import CubePower

@[expose] public section

namespace Separation

/-- The general reduction with the remaining square brackets provided separately. -/
theorem reduce_to_brackets (height : Brocard.FiberCalc.SignedBound) (sq : SmallSquares)
    (n m k : ℕ) (hn : 8 ≤ n) (hk : 2 ≤ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ)^k| :=
  assemblage height sq cube_power_small n m k hn hk

end Separation
