module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w37376 : Window 37376 37504 (factLit% 37376) (factLit% 37504) :=
  certify 37376 128 (factLit% 37376) (factLit% 37504) (by decide +kernel) (by decide +kernel)

theorem w37504 : Window 37504 37632 (factLit% 37504) (factLit% 37632) :=
  certify 37504 128 (factLit% 37504) (factLit% 37632) (by decide +kernel) (by decide +kernel)

theorem w37632 : Window 37632 37760 (factLit% 37632) (factLit% 37760) :=
  certify 37632 128 (factLit% 37632) (factLit% 37760) (by decide +kernel) (by decide +kernel)

theorem w37760 : Window 37760 37888 (factLit% 37760) (factLit% 37888) :=
  certify 37760 128 (factLit% 37760) (factLit% 37888) (by decide +kernel) (by decide +kernel)

theorem part73 : Window 37376 37888 (factLit% 37376) (factLit% 37888) :=
  join w37376 (join w37504 (join w37632 (w37760)))

end Separation.SquareCheck
