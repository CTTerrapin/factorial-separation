module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w16896 : Window 16896 17024 (factLit% 16896) (factLit% 17024) :=
  certify 16896 128 (factLit% 16896) (factLit% 17024) (by decide +kernel) (by decide +kernel)

theorem w17024 : Window 17024 17152 (factLit% 17024) (factLit% 17152) :=
  certify 17024 128 (factLit% 17024) (factLit% 17152) (by decide +kernel) (by decide +kernel)

theorem w17152 : Window 17152 17280 (factLit% 17152) (factLit% 17280) :=
  certify 17152 128 (factLit% 17152) (factLit% 17280) (by decide +kernel) (by decide +kernel)

theorem w17280 : Window 17280 17408 (factLit% 17280) (factLit% 17408) :=
  certify 17280 128 (factLit% 17280) (factLit% 17408) (by decide +kernel) (by decide +kernel)

theorem part33 : Window 16896 17408 (factLit% 16896) (factLit% 17408) :=
  join w16896 (join w17024 (join w17152 (w17280)))

end Separation.SquareCheck
