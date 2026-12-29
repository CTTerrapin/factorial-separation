module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w44544 : Window 44544 44672 (factLit% 44544) (factLit% 44672) :=
  certify 44544 128 (factLit% 44544) (factLit% 44672) (by decide +kernel) (by decide +kernel)

theorem w44672 : Window 44672 44800 (factLit% 44672) (factLit% 44800) :=
  certify 44672 128 (factLit% 44672) (factLit% 44800) (by decide +kernel) (by decide +kernel)

theorem w44800 : Window 44800 44928 (factLit% 44800) (factLit% 44928) :=
  certify 44800 128 (factLit% 44800) (factLit% 44928) (by decide +kernel) (by decide +kernel)

theorem w44928 : Window 44928 45056 (factLit% 44928) (factLit% 45056) :=
  certify 44928 128 (factLit% 44928) (factLit% 45056) (by decide +kernel) (by decide +kernel)

theorem part87 : Window 44544 45056 (factLit% 44544) (factLit% 45056) :=
  join w44544 (join w44672 (join w44800 (w44928)))

end Separation.SquareCheck
