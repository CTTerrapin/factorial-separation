module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w48128 : Window 48128 48256 (factLit% 48128) (factLit% 48256) :=
  certify 48128 128 (factLit% 48128) (factLit% 48256) (by decide +kernel) (by decide +kernel)

theorem w48256 : Window 48256 48384 (factLit% 48256) (factLit% 48384) :=
  certify 48256 128 (factLit% 48256) (factLit% 48384) (by decide +kernel) (by decide +kernel)

theorem w48384 : Window 48384 48512 (factLit% 48384) (factLit% 48512) :=
  certify 48384 128 (factLit% 48384) (factLit% 48512) (by decide +kernel) (by decide +kernel)

theorem w48512 : Window 48512 48640 (factLit% 48512) (factLit% 48640) :=
  certify 48512 128 (factLit% 48512) (factLit% 48640) (by decide +kernel) (by decide +kernel)

theorem part94 : Window 48128 48640 (factLit% 48128) (factLit% 48640) :=
  join w48128 (join w48256 (join w48384 (w48512)))

end Separation.SquareCheck
