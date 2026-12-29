module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w20992 : Window 20992 21120 (factLit% 20992) (factLit% 21120) :=
  certify 20992 128 (factLit% 20992) (factLit% 21120) (by decide +kernel) (by decide +kernel)

theorem w21120 : Window 21120 21248 (factLit% 21120) (factLit% 21248) :=
  certify 21120 128 (factLit% 21120) (factLit% 21248) (by decide +kernel) (by decide +kernel)

theorem w21248 : Window 21248 21376 (factLit% 21248) (factLit% 21376) :=
  certify 21248 128 (factLit% 21248) (factLit% 21376) (by decide +kernel) (by decide +kernel)

theorem w21376 : Window 21376 21504 (factLit% 21376) (factLit% 21504) :=
  certify 21376 128 (factLit% 21376) (factLit% 21504) (by decide +kernel) (by decide +kernel)

theorem part41 : Window 20992 21504 (factLit% 20992) (factLit% 21504) :=
  join w20992 (join w21120 (join w21248 (w21376)))

end Separation.SquareCheck
