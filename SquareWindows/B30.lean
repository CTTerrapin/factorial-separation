module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w15360 : Window 15360 15488 (factLit% 15360) (factLit% 15488) :=
  certify 15360 128 (factLit% 15360) (factLit% 15488) (by decide +kernel) (by decide +kernel)

theorem w15488 : Window 15488 15616 (factLit% 15488) (factLit% 15616) :=
  certify 15488 128 (factLit% 15488) (factLit% 15616) (by decide +kernel) (by decide +kernel)

theorem w15616 : Window 15616 15744 (factLit% 15616) (factLit% 15744) :=
  certify 15616 128 (factLit% 15616) (factLit% 15744) (by decide +kernel) (by decide +kernel)

theorem w15744 : Window 15744 15872 (factLit% 15744) (factLit% 15872) :=
  certify 15744 128 (factLit% 15744) (factLit% 15872) (by decide +kernel) (by decide +kernel)

theorem part30 : Window 15360 15872 (factLit% 15360) (factLit% 15872) :=
  join w15360 (join w15488 (join w15616 (w15744)))

end Separation.SquareCheck
