module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w18432 : Window 18432 18560 (factLit% 18432) (factLit% 18560) :=
  certify 18432 128 (factLit% 18432) (factLit% 18560) (by decide +kernel) (by decide +kernel)

theorem w18560 : Window 18560 18688 (factLit% 18560) (factLit% 18688) :=
  certify 18560 128 (factLit% 18560) (factLit% 18688) (by decide +kernel) (by decide +kernel)

theorem w18688 : Window 18688 18816 (factLit% 18688) (factLit% 18816) :=
  certify 18688 128 (factLit% 18688) (factLit% 18816) (by decide +kernel) (by decide +kernel)

theorem w18816 : Window 18816 18944 (factLit% 18816) (factLit% 18944) :=
  certify 18816 128 (factLit% 18816) (factLit% 18944) (by decide +kernel) (by decide +kernel)

theorem part36 : Window 18432 18944 (factLit% 18432) (factLit% 18944) :=
  join w18432 (join w18560 (join w18688 (w18816)))

end Separation.SquareCheck
