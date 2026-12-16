module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w39936 : Window 39936 40064 (factLit% 39936) (factLit% 40064) :=
  certify 39936 128 (factLit% 39936) (factLit% 40064) (by decide +kernel) (by decide +kernel)

theorem w40064 : Window 40064 40192 (factLit% 40064) (factLit% 40192) :=
  certify 40064 128 (factLit% 40064) (factLit% 40192) (by decide +kernel) (by decide +kernel)

theorem w40192 : Window 40192 40320 (factLit% 40192) (factLit% 40320) :=
  certify 40192 128 (factLit% 40192) (factLit% 40320) (by decide +kernel) (by decide +kernel)

theorem w40320 : Window 40320 40448 (factLit% 40320) (factLit% 40448) :=
  certify 40320 128 (factLit% 40320) (factLit% 40448) (by decide +kernel) (by decide +kernel)

theorem part78 : Window 39936 40448 (factLit% 39936) (factLit% 40448) :=
  join w39936 (join w40064 (join w40192 (w40320)))

end Separation.SquareCheck
