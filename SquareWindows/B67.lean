module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w34304 : Window 34304 34432 (factLit% 34304) (factLit% 34432) :=
  certify 34304 128 (factLit% 34304) (factLit% 34432) (by decide +kernel) (by decide +kernel)

theorem w34432 : Window 34432 34560 (factLit% 34432) (factLit% 34560) :=
  certify 34432 128 (factLit% 34432) (factLit% 34560) (by decide +kernel) (by decide +kernel)

theorem w34560 : Window 34560 34688 (factLit% 34560) (factLit% 34688) :=
  certify 34560 128 (factLit% 34560) (factLit% 34688) (by decide +kernel) (by decide +kernel)

theorem w34688 : Window 34688 34816 (factLit% 34688) (factLit% 34816) :=
  certify 34688 128 (factLit% 34688) (factLit% 34816) (by decide +kernel) (by decide +kernel)

theorem part67 : Window 34304 34816 (factLit% 34304) (factLit% 34816) :=
  join w34304 (join w34432 (join w34560 (w34688)))

end Separation.SquareCheck
