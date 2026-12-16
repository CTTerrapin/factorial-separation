module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w1536 : Window 1536 1664 (factLit% 1536) (factLit% 1664) :=
  certify 1536 128 (factLit% 1536) (factLit% 1664) (by decide +kernel) (by decide +kernel)

theorem w1664 : Window 1664 1792 (factLit% 1664) (factLit% 1792) :=
  certify 1664 128 (factLit% 1664) (factLit% 1792) (by decide +kernel) (by decide +kernel)

theorem w1792 : Window 1792 1920 (factLit% 1792) (factLit% 1920) :=
  certify 1792 128 (factLit% 1792) (factLit% 1920) (by decide +kernel) (by decide +kernel)

theorem w1920 : Window 1920 2048 (factLit% 1920) (factLit% 2048) :=
  certify 1920 128 (factLit% 1920) (factLit% 2048) (by decide +kernel) (by decide +kernel)

theorem part3 : Window 1536 2048 (factLit% 1536) (factLit% 2048) :=
  join w1536 (join w1664 (join w1792 (w1920)))

end Separation.SquareCheck
