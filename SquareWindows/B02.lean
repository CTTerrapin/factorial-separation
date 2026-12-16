module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w1024 : Window 1024 1152 (factLit% 1024) (factLit% 1152) :=
  certify 1024 128 (factLit% 1024) (factLit% 1152) (by decide +kernel) (by decide +kernel)

theorem w1152 : Window 1152 1280 (factLit% 1152) (factLit% 1280) :=
  certify 1152 128 (factLit% 1152) (factLit% 1280) (by decide +kernel) (by decide +kernel)

theorem w1280 : Window 1280 1408 (factLit% 1280) (factLit% 1408) :=
  certify 1280 128 (factLit% 1280) (factLit% 1408) (by decide +kernel) (by decide +kernel)

theorem w1408 : Window 1408 1536 (factLit% 1408) (factLit% 1536) :=
  certify 1408 128 (factLit% 1408) (factLit% 1536) (by decide +kernel) (by decide +kernel)

theorem part2 : Window 1024 1536 (factLit% 1024) (factLit% 1536) :=
  join w1024 (join w1152 (join w1280 (w1408)))

end Separation.SquareCheck
