module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w42496 : Window 42496 42624 (factLit% 42496) (factLit% 42624) :=
  certify 42496 128 (factLit% 42496) (factLit% 42624) (by decide +kernel) (by decide +kernel)

theorem w42624 : Window 42624 42752 (factLit% 42624) (factLit% 42752) :=
  certify 42624 128 (factLit% 42624) (factLit% 42752) (by decide +kernel) (by decide +kernel)

theorem w42752 : Window 42752 42880 (factLit% 42752) (factLit% 42880) :=
  certify 42752 128 (factLit% 42752) (factLit% 42880) (by decide +kernel) (by decide +kernel)

theorem w42880 : Window 42880 43008 (factLit% 42880) (factLit% 43008) :=
  certify 42880 128 (factLit% 42880) (factLit% 43008) (by decide +kernel) (by decide +kernel)

theorem part83 : Window 42496 43008 (factLit% 42496) (factLit% 43008) :=
  join w42496 (join w42624 (join w42752 (w42880)))

end Separation.SquareCheck
