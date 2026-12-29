module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w19456 : Window 19456 19584 (factLit% 19456) (factLit% 19584) :=
  certify 19456 128 (factLit% 19456) (factLit% 19584) (by decide +kernel) (by decide +kernel)

theorem w19584 : Window 19584 19712 (factLit% 19584) (factLit% 19712) :=
  certify 19584 128 (factLit% 19584) (factLit% 19712) (by decide +kernel) (by decide +kernel)

theorem w19712 : Window 19712 19840 (factLit% 19712) (factLit% 19840) :=
  certify 19712 128 (factLit% 19712) (factLit% 19840) (by decide +kernel) (by decide +kernel)

theorem w19840 : Window 19840 19968 (factLit% 19840) (factLit% 19968) :=
  certify 19840 128 (factLit% 19840) (factLit% 19968) (by decide +kernel) (by decide +kernel)

theorem part38 : Window 19456 19968 (factLit% 19456) (factLit% 19968) :=
  join w19456 (join w19584 (join w19712 (w19840)))

end Separation.SquareCheck
