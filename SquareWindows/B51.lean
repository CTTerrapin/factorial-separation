module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w26112 : Window 26112 26240 (factLit% 26112) (factLit% 26240) :=
  certify 26112 128 (factLit% 26112) (factLit% 26240) (by decide +kernel) (by decide +kernel)

theorem w26240 : Window 26240 26368 (factLit% 26240) (factLit% 26368) :=
  certify 26240 128 (factLit% 26240) (factLit% 26368) (by decide +kernel) (by decide +kernel)

theorem w26368 : Window 26368 26496 (factLit% 26368) (factLit% 26496) :=
  certify 26368 128 (factLit% 26368) (factLit% 26496) (by decide +kernel) (by decide +kernel)

theorem w26496 : Window 26496 26624 (factLit% 26496) (factLit% 26624) :=
  certify 26496 128 (factLit% 26496) (factLit% 26624) (by decide +kernel) (by decide +kernel)

theorem part51 : Window 26112 26624 (factLit% 26112) (factLit% 26624) :=
  join w26112 (join w26240 (join w26368 (w26496)))

end Separation.SquareCheck
