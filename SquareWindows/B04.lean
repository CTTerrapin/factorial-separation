module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w2048 : Window 2048 2176 (factLit% 2048) (factLit% 2176) :=
  certify 2048 128 (factLit% 2048) (factLit% 2176) (by decide +kernel) (by decide +kernel)

theorem w2176 : Window 2176 2304 (factLit% 2176) (factLit% 2304) :=
  certify 2176 128 (factLit% 2176) (factLit% 2304) (by decide +kernel) (by decide +kernel)

theorem w2304 : Window 2304 2432 (factLit% 2304) (factLit% 2432) :=
  certify 2304 128 (factLit% 2304) (factLit% 2432) (by decide +kernel) (by decide +kernel)

theorem w2432 : Window 2432 2560 (factLit% 2432) (factLit% 2560) :=
  certify 2432 128 (factLit% 2432) (factLit% 2560) (by decide +kernel) (by decide +kernel)

theorem part4 : Window 2048 2560 (factLit% 2048) (factLit% 2560) :=
  join w2048 (join w2176 (join w2304 (w2432)))

end Separation.SquareCheck
