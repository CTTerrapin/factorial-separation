module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w40448 : Window 40448 40576 (factLit% 40448) (factLit% 40576) :=
  certify 40448 128 (factLit% 40448) (factLit% 40576) (by decide +kernel) (by decide +kernel)

theorem w40576 : Window 40576 40704 (factLit% 40576) (factLit% 40704) :=
  certify 40576 128 (factLit% 40576) (factLit% 40704) (by decide +kernel) (by decide +kernel)

theorem w40704 : Window 40704 40832 (factLit% 40704) (factLit% 40832) :=
  certify 40704 128 (factLit% 40704) (factLit% 40832) (by decide +kernel) (by decide +kernel)

theorem w40832 : Window 40832 40960 (factLit% 40832) (factLit% 40960) :=
  certify 40832 128 (factLit% 40832) (factLit% 40960) (by decide +kernel) (by decide +kernel)

theorem part79 : Window 40448 40960 (factLit% 40448) (factLit% 40960) :=
  join w40448 (join w40576 (join w40704 (w40832)))

end Separation.SquareCheck
