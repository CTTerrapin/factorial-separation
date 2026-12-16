module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w8192 : Window 8192 8320 (factLit% 8192) (factLit% 8320) :=
  certify 8192 128 (factLit% 8192) (factLit% 8320) (by decide +kernel) (by decide +kernel)

theorem w8320 : Window 8320 8448 (factLit% 8320) (factLit% 8448) :=
  certify 8320 128 (factLit% 8320) (factLit% 8448) (by decide +kernel) (by decide +kernel)

theorem w8448 : Window 8448 8576 (factLit% 8448) (factLit% 8576) :=
  certify 8448 128 (factLit% 8448) (factLit% 8576) (by decide +kernel) (by decide +kernel)

theorem w8576 : Window 8576 8704 (factLit% 8576) (factLit% 8704) :=
  certify 8576 128 (factLit% 8576) (factLit% 8704) (by decide +kernel) (by decide +kernel)

theorem part16 : Window 8192 8704 (factLit% 8192) (factLit% 8704) :=
  join w8192 (join w8320 (join w8448 (w8576)))

end Separation.SquareCheck
