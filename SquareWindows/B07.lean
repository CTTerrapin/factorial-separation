module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w3584 : Window 3584 3712 (factLit% 3584) (factLit% 3712) :=
  certify 3584 128 (factLit% 3584) (factLit% 3712) (by decide +kernel) (by decide +kernel)

theorem w3712 : Window 3712 3840 (factLit% 3712) (factLit% 3840) :=
  certify 3712 128 (factLit% 3712) (factLit% 3840) (by decide +kernel) (by decide +kernel)

theorem w3840 : Window 3840 3968 (factLit% 3840) (factLit% 3968) :=
  certify 3840 128 (factLit% 3840) (factLit% 3968) (by decide +kernel) (by decide +kernel)

theorem w3968 : Window 3968 4096 (factLit% 3968) (factLit% 4096) :=
  certify 3968 128 (factLit% 3968) (factLit% 4096) (by decide +kernel) (by decide +kernel)

theorem part7 : Window 3584 4096 (factLit% 3584) (factLit% 4096) :=
  join w3584 (join w3712 (join w3840 (w3968)))

end Separation.SquareCheck
