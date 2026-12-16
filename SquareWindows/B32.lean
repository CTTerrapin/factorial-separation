module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w16384 : Window 16384 16512 (factLit% 16384) (factLit% 16512) :=
  certify 16384 128 (factLit% 16384) (factLit% 16512) (by decide +kernel) (by decide +kernel)

theorem w16512 : Window 16512 16640 (factLit% 16512) (factLit% 16640) :=
  certify 16512 128 (factLit% 16512) (factLit% 16640) (by decide +kernel) (by decide +kernel)

theorem w16640 : Window 16640 16768 (factLit% 16640) (factLit% 16768) :=
  certify 16640 128 (factLit% 16640) (factLit% 16768) (by decide +kernel) (by decide +kernel)

theorem w16768 : Window 16768 16896 (factLit% 16768) (factLit% 16896) :=
  certify 16768 128 (factLit% 16768) (factLit% 16896) (by decide +kernel) (by decide +kernel)

theorem part32 : Window 16384 16896 (factLit% 16384) (factLit% 16896) :=
  join w16384 (join w16512 (join w16640 (w16768)))

end Separation.SquareCheck
