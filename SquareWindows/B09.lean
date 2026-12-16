module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w4608 : Window 4608 4736 (factLit% 4608) (factLit% 4736) :=
  certify 4608 128 (factLit% 4608) (factLit% 4736) (by decide +kernel) (by decide +kernel)

theorem w4736 : Window 4736 4864 (factLit% 4736) (factLit% 4864) :=
  certify 4736 128 (factLit% 4736) (factLit% 4864) (by decide +kernel) (by decide +kernel)

theorem w4864 : Window 4864 4992 (factLit% 4864) (factLit% 4992) :=
  certify 4864 128 (factLit% 4864) (factLit% 4992) (by decide +kernel) (by decide +kernel)

theorem w4992 : Window 4992 5120 (factLit% 4992) (factLit% 5120) :=
  certify 4992 128 (factLit% 4992) (factLit% 5120) (by decide +kernel) (by decide +kernel)

theorem part9 : Window 4608 5120 (factLit% 4608) (factLit% 5120) :=
  join w4608 (join w4736 (join w4864 (w4992)))

end Separation.SquareCheck
