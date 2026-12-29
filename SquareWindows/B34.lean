module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w17408 : Window 17408 17536 (factLit% 17408) (factLit% 17536) :=
  certify 17408 128 (factLit% 17408) (factLit% 17536) (by decide +kernel) (by decide +kernel)

theorem w17536 : Window 17536 17664 (factLit% 17536) (factLit% 17664) :=
  certify 17536 128 (factLit% 17536) (factLit% 17664) (by decide +kernel) (by decide +kernel)

theorem w17664 : Window 17664 17792 (factLit% 17664) (factLit% 17792) :=
  certify 17664 128 (factLit% 17664) (factLit% 17792) (by decide +kernel) (by decide +kernel)

theorem w17792 : Window 17792 17920 (factLit% 17792) (factLit% 17920) :=
  certify 17792 128 (factLit% 17792) (factLit% 17920) (by decide +kernel) (by decide +kernel)

theorem part34 : Window 17408 17920 (factLit% 17408) (factLit% 17920) :=
  join w17408 (join w17536 (join w17664 (w17792)))

end Separation.SquareCheck
