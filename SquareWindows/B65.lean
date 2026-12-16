module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w33280 : Window 33280 33408 (factLit% 33280) (factLit% 33408) :=
  certify 33280 128 (factLit% 33280) (factLit% 33408) (by decide +kernel) (by decide +kernel)

theorem w33408 : Window 33408 33536 (factLit% 33408) (factLit% 33536) :=
  certify 33408 128 (factLit% 33408) (factLit% 33536) (by decide +kernel) (by decide +kernel)

theorem w33536 : Window 33536 33664 (factLit% 33536) (factLit% 33664) :=
  certify 33536 128 (factLit% 33536) (factLit% 33664) (by decide +kernel) (by decide +kernel)

theorem w33664 : Window 33664 33792 (factLit% 33664) (factLit% 33792) :=
  certify 33664 128 (factLit% 33664) (factLit% 33792) (by decide +kernel) (by decide +kernel)

theorem part65 : Window 33280 33792 (factLit% 33280) (factLit% 33792) :=
  join w33280 (join w33408 (join w33536 (w33664)))

end Separation.SquareCheck
