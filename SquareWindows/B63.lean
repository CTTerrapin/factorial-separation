module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w32256 : Window 32256 32384 (factLit% 32256) (factLit% 32384) :=
  certify 32256 128 (factLit% 32256) (factLit% 32384) (by decide +kernel) (by decide +kernel)

theorem w32384 : Window 32384 32512 (factLit% 32384) (factLit% 32512) :=
  certify 32384 128 (factLit% 32384) (factLit% 32512) (by decide +kernel) (by decide +kernel)

theorem w32512 : Window 32512 32640 (factLit% 32512) (factLit% 32640) :=
  certify 32512 128 (factLit% 32512) (factLit% 32640) (by decide +kernel) (by decide +kernel)

theorem w32640 : Window 32640 32768 (factLit% 32640) (factLit% 32768) :=
  certify 32640 128 (factLit% 32640) (factLit% 32768) (by decide +kernel) (by decide +kernel)

theorem part63 : Window 32256 32768 (factLit% 32256) (factLit% 32768) :=
  join w32256 (join w32384 (join w32512 (w32640)))

end Separation.SquareCheck
