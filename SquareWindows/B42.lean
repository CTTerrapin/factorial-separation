module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w21504 : Window 21504 21632 (factLit% 21504) (factLit% 21632) :=
  certify 21504 128 (factLit% 21504) (factLit% 21632) (by decide +kernel) (by decide +kernel)

theorem w21632 : Window 21632 21760 (factLit% 21632) (factLit% 21760) :=
  certify 21632 128 (factLit% 21632) (factLit% 21760) (by decide +kernel) (by decide +kernel)

theorem w21760 : Window 21760 21888 (factLit% 21760) (factLit% 21888) :=
  certify 21760 128 (factLit% 21760) (factLit% 21888) (by decide +kernel) (by decide +kernel)

theorem w21888 : Window 21888 22016 (factLit% 21888) (factLit% 22016) :=
  certify 21888 128 (factLit% 21888) (factLit% 22016) (by decide +kernel) (by decide +kernel)

theorem part42 : Window 21504 22016 (factLit% 21504) (factLit% 22016) :=
  join w21504 (join w21632 (join w21760 (w21888)))

end Separation.SquareCheck
