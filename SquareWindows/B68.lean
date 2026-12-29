module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w34816 : Window 34816 34944 (factLit% 34816) (factLit% 34944) :=
  certify 34816 128 (factLit% 34816) (factLit% 34944) (by decide +kernel) (by decide +kernel)

theorem w34944 : Window 34944 35072 (factLit% 34944) (factLit% 35072) :=
  certify 34944 128 (factLit% 34944) (factLit% 35072) (by decide +kernel) (by decide +kernel)

theorem w35072 : Window 35072 35200 (factLit% 35072) (factLit% 35200) :=
  certify 35072 128 (factLit% 35072) (factLit% 35200) (by decide +kernel) (by decide +kernel)

theorem w35200 : Window 35200 35328 (factLit% 35200) (factLit% 35328) :=
  certify 35200 128 (factLit% 35200) (factLit% 35328) (by decide +kernel) (by decide +kernel)

theorem part68 : Window 34816 35328 (factLit% 34816) (factLit% 35328) :=
  join w34816 (join w34944 (join w35072 (w35200)))

end Separation.SquareCheck
