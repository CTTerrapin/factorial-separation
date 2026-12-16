module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w4096 : Window 4096 4224 (factLit% 4096) (factLit% 4224) :=
  certify 4096 128 (factLit% 4096) (factLit% 4224) (by decide +kernel) (by decide +kernel)

theorem w4224 : Window 4224 4352 (factLit% 4224) (factLit% 4352) :=
  certify 4224 128 (factLit% 4224) (factLit% 4352) (by decide +kernel) (by decide +kernel)

theorem w4352 : Window 4352 4480 (factLit% 4352) (factLit% 4480) :=
  certify 4352 128 (factLit% 4352) (factLit% 4480) (by decide +kernel) (by decide +kernel)

theorem w4480 : Window 4480 4608 (factLit% 4480) (factLit% 4608) :=
  certify 4480 128 (factLit% 4480) (factLit% 4608) (by decide +kernel) (by decide +kernel)

theorem part8 : Window 4096 4608 (factLit% 4096) (factLit% 4608) :=
  join w4096 (join w4224 (join w4352 (w4480)))

end Separation.SquareCheck
