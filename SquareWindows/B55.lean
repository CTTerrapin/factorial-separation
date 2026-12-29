module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w28160 : Window 28160 28288 (factLit% 28160) (factLit% 28288) :=
  certify 28160 128 (factLit% 28160) (factLit% 28288) (by decide +kernel) (by decide +kernel)

theorem w28288 : Window 28288 28416 (factLit% 28288) (factLit% 28416) :=
  certify 28288 128 (factLit% 28288) (factLit% 28416) (by decide +kernel) (by decide +kernel)

theorem w28416 : Window 28416 28544 (factLit% 28416) (factLit% 28544) :=
  certify 28416 128 (factLit% 28416) (factLit% 28544) (by decide +kernel) (by decide +kernel)

theorem w28544 : Window 28544 28672 (factLit% 28544) (factLit% 28672) :=
  certify 28544 128 (factLit% 28544) (factLit% 28672) (by decide +kernel) (by decide +kernel)

theorem part55 : Window 28160 28672 (factLit% 28160) (factLit% 28672) :=
  join w28160 (join w28288 (join w28416 (w28544)))

end Separation.SquareCheck
