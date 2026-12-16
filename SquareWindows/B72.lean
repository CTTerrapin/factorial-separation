module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w36864 : Window 36864 36992 (factLit% 36864) (factLit% 36992) :=
  certify 36864 128 (factLit% 36864) (factLit% 36992) (by decide +kernel) (by decide +kernel)

theorem w36992 : Window 36992 37120 (factLit% 36992) (factLit% 37120) :=
  certify 36992 128 (factLit% 36992) (factLit% 37120) (by decide +kernel) (by decide +kernel)

theorem w37120 : Window 37120 37248 (factLit% 37120) (factLit% 37248) :=
  certify 37120 128 (factLit% 37120) (factLit% 37248) (by decide +kernel) (by decide +kernel)

theorem w37248 : Window 37248 37376 (factLit% 37248) (factLit% 37376) :=
  certify 37248 128 (factLit% 37248) (factLit% 37376) (by decide +kernel) (by decide +kernel)

theorem part72 : Window 36864 37376 (factLit% 36864) (factLit% 37376) :=
  join w36864 (join w36992 (join w37120 (w37248)))

end Separation.SquareCheck
