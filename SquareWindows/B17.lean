module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w8704 : Window 8704 8832 (factLit% 8704) (factLit% 8832) :=
  certify 8704 128 (factLit% 8704) (factLit% 8832) (by decide +kernel) (by decide +kernel)

theorem w8832 : Window 8832 8960 (factLit% 8832) (factLit% 8960) :=
  certify 8832 128 (factLit% 8832) (factLit% 8960) (by decide +kernel) (by decide +kernel)

theorem w8960 : Window 8960 9088 (factLit% 8960) (factLit% 9088) :=
  certify 8960 128 (factLit% 8960) (factLit% 9088) (by decide +kernel) (by decide +kernel)

theorem w9088 : Window 9088 9216 (factLit% 9088) (factLit% 9216) :=
  certify 9088 128 (factLit% 9088) (factLit% 9216) (by decide +kernel) (by decide +kernel)

theorem part17 : Window 8704 9216 (factLit% 8704) (factLit% 9216) :=
  join w8704 (join w8832 (join w8960 (w9088)))

end Separation.SquareCheck
