module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w20480 : Window 20480 20608 (factLit% 20480) (factLit% 20608) :=
  certify 20480 128 (factLit% 20480) (factLit% 20608) (by decide +kernel) (by decide +kernel)

theorem w20608 : Window 20608 20736 (factLit% 20608) (factLit% 20736) :=
  certify 20608 128 (factLit% 20608) (factLit% 20736) (by decide +kernel) (by decide +kernel)

theorem w20736 : Window 20736 20864 (factLit% 20736) (factLit% 20864) :=
  certify 20736 128 (factLit% 20736) (factLit% 20864) (by decide +kernel) (by decide +kernel)

theorem w20864 : Window 20864 20992 (factLit% 20864) (factLit% 20992) :=
  certify 20864 128 (factLit% 20864) (factLit% 20992) (by decide +kernel) (by decide +kernel)

theorem part40 : Window 20480 20992 (factLit% 20480) (factLit% 20992) :=
  join w20480 (join w20608 (join w20736 (w20864)))

end Separation.SquareCheck
