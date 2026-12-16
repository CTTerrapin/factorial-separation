module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w2560 : Window 2560 2688 (factLit% 2560) (factLit% 2688) :=
  certify 2560 128 (factLit% 2560) (factLit% 2688) (by decide +kernel) (by decide +kernel)

theorem w2688 : Window 2688 2816 (factLit% 2688) (factLit% 2816) :=
  certify 2688 128 (factLit% 2688) (factLit% 2816) (by decide +kernel) (by decide +kernel)

theorem w2816 : Window 2816 2944 (factLit% 2816) (factLit% 2944) :=
  certify 2816 128 (factLit% 2816) (factLit% 2944) (by decide +kernel) (by decide +kernel)

theorem w2944 : Window 2944 3072 (factLit% 2944) (factLit% 3072) :=
  certify 2944 128 (factLit% 2944) (factLit% 3072) (by decide +kernel) (by decide +kernel)

theorem part5 : Window 2560 3072 (factLit% 2560) (factLit% 3072) :=
  join w2560 (join w2688 (join w2816 (w2944)))

end Separation.SquareCheck
