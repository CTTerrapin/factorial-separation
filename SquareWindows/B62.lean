module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w31744 : Window 31744 31872 (factLit% 31744) (factLit% 31872) :=
  certify 31744 128 (factLit% 31744) (factLit% 31872) (by decide +kernel) (by decide +kernel)

theorem w31872 : Window 31872 32000 (factLit% 31872) (factLit% 32000) :=
  certify 31872 128 (factLit% 31872) (factLit% 32000) (by decide +kernel) (by decide +kernel)

theorem w32000 : Window 32000 32128 (factLit% 32000) (factLit% 32128) :=
  certify 32000 128 (factLit% 32000) (factLit% 32128) (by decide +kernel) (by decide +kernel)

theorem w32128 : Window 32128 32256 (factLit% 32128) (factLit% 32256) :=
  certify 32128 128 (factLit% 32128) (factLit% 32256) (by decide +kernel) (by decide +kernel)

theorem part62 : Window 31744 32256 (factLit% 31744) (factLit% 32256) :=
  join w31744 (join w31872 (join w32000 (w32128)))

end Separation.SquareCheck
