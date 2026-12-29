module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w10240 : Window 10240 10368 (factLit% 10240) (factLit% 10368) :=
  certify 10240 128 (factLit% 10240) (factLit% 10368) (by decide +kernel) (by decide +kernel)

theorem w10368 : Window 10368 10496 (factLit% 10368) (factLit% 10496) :=
  certify 10368 128 (factLit% 10368) (factLit% 10496) (by decide +kernel) (by decide +kernel)

theorem w10496 : Window 10496 10624 (factLit% 10496) (factLit% 10624) :=
  certify 10496 128 (factLit% 10496) (factLit% 10624) (by decide +kernel) (by decide +kernel)

theorem w10624 : Window 10624 10752 (factLit% 10624) (factLit% 10752) :=
  certify 10624 128 (factLit% 10624) (factLit% 10752) (by decide +kernel) (by decide +kernel)

theorem part20 : Window 10240 10752 (factLit% 10240) (factLit% 10752) :=
  join w10240 (join w10368 (join w10496 (w10624)))

end Separation.SquareCheck
