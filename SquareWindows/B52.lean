module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w26624 : Window 26624 26752 (factLit% 26624) (factLit% 26752) :=
  certify 26624 128 (factLit% 26624) (factLit% 26752) (by decide +kernel) (by decide +kernel)

theorem w26752 : Window 26752 26880 (factLit% 26752) (factLit% 26880) :=
  certify 26752 128 (factLit% 26752) (factLit% 26880) (by decide +kernel) (by decide +kernel)

theorem w26880 : Window 26880 27008 (factLit% 26880) (factLit% 27008) :=
  certify 26880 128 (factLit% 26880) (factLit% 27008) (by decide +kernel) (by decide +kernel)

theorem w27008 : Window 27008 27136 (factLit% 27008) (factLit% 27136) :=
  certify 27008 128 (factLit% 27008) (factLit% 27136) (by decide +kernel) (by decide +kernel)

theorem part52 : Window 26624 27136 (factLit% 26624) (factLit% 27136) :=
  join w26624 (join w26752 (join w26880 (w27008)))

end Separation.SquareCheck
