module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w10752 : Window 10752 10880 (factLit% 10752) (factLit% 10880) :=
  certify 10752 128 (factLit% 10752) (factLit% 10880) (by decide +kernel) (by decide +kernel)

theorem w10880 : Window 10880 11008 (factLit% 10880) (factLit% 11008) :=
  certify 10880 128 (factLit% 10880) (factLit% 11008) (by decide +kernel) (by decide +kernel)

theorem w11008 : Window 11008 11136 (factLit% 11008) (factLit% 11136) :=
  certify 11008 128 (factLit% 11008) (factLit% 11136) (by decide +kernel) (by decide +kernel)

theorem w11136 : Window 11136 11264 (factLit% 11136) (factLit% 11264) :=
  certify 11136 128 (factLit% 11136) (factLit% 11264) (by decide +kernel) (by decide +kernel)

theorem part21 : Window 10752 11264 (factLit% 10752) (factLit% 11264) :=
  join w10752 (join w10880 (join w11008 (w11136)))

end Separation.SquareCheck
