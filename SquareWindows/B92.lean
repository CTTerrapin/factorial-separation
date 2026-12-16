module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w47104 : Window 47104 47232 (factLit% 47104) (factLit% 47232) :=
  certify 47104 128 (factLit% 47104) (factLit% 47232) (by decide +kernel) (by decide +kernel)

theorem w47232 : Window 47232 47360 (factLit% 47232) (factLit% 47360) :=
  certify 47232 128 (factLit% 47232) (factLit% 47360) (by decide +kernel) (by decide +kernel)

theorem w47360 : Window 47360 47488 (factLit% 47360) (factLit% 47488) :=
  certify 47360 128 (factLit% 47360) (factLit% 47488) (by decide +kernel) (by decide +kernel)

theorem w47488 : Window 47488 47616 (factLit% 47488) (factLit% 47616) :=
  certify 47488 128 (factLit% 47488) (factLit% 47616) (by decide +kernel) (by decide +kernel)

theorem part92 : Window 47104 47616 (factLit% 47104) (factLit% 47616) :=
  join w47104 (join w47232 (join w47360 (w47488)))

end Separation.SquareCheck
