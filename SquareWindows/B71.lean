module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w36352 : Window 36352 36480 (factLit% 36352) (factLit% 36480) :=
  certify 36352 128 (factLit% 36352) (factLit% 36480) (by decide +kernel) (by decide +kernel)

theorem w36480 : Window 36480 36608 (factLit% 36480) (factLit% 36608) :=
  certify 36480 128 (factLit% 36480) (factLit% 36608) (by decide +kernel) (by decide +kernel)

theorem w36608 : Window 36608 36736 (factLit% 36608) (factLit% 36736) :=
  certify 36608 128 (factLit% 36608) (factLit% 36736) (by decide +kernel) (by decide +kernel)

theorem w36736 : Window 36736 36864 (factLit% 36736) (factLit% 36864) :=
  certify 36736 128 (factLit% 36736) (factLit% 36864) (by decide +kernel) (by decide +kernel)

theorem part71 : Window 36352 36864 (factLit% 36352) (factLit% 36864) :=
  join w36352 (join w36480 (join w36608 (w36736)))

end Separation.SquareCheck
