module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w12288 : Window 12288 12416 (factLit% 12288) (factLit% 12416) :=
  certify 12288 128 (factLit% 12288) (factLit% 12416) (by decide +kernel) (by decide +kernel)

theorem w12416 : Window 12416 12544 (factLit% 12416) (factLit% 12544) :=
  certify 12416 128 (factLit% 12416) (factLit% 12544) (by decide +kernel) (by decide +kernel)

theorem w12544 : Window 12544 12672 (factLit% 12544) (factLit% 12672) :=
  certify 12544 128 (factLit% 12544) (factLit% 12672) (by decide +kernel) (by decide +kernel)

theorem w12672 : Window 12672 12800 (factLit% 12672) (factLit% 12800) :=
  certify 12672 128 (factLit% 12672) (factLit% 12800) (by decide +kernel) (by decide +kernel)

theorem part24 : Window 12288 12800 (factLit% 12288) (factLit% 12800) :=
  join w12288 (join w12416 (join w12544 (w12672)))

end Separation.SquareCheck
