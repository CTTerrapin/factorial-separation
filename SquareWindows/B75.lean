module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w38400 : Window 38400 38528 (factLit% 38400) (factLit% 38528) :=
  certify 38400 128 (factLit% 38400) (factLit% 38528) (by decide +kernel) (by decide +kernel)

theorem w38528 : Window 38528 38656 (factLit% 38528) (factLit% 38656) :=
  certify 38528 128 (factLit% 38528) (factLit% 38656) (by decide +kernel) (by decide +kernel)

theorem w38656 : Window 38656 38784 (factLit% 38656) (factLit% 38784) :=
  certify 38656 128 (factLit% 38656) (factLit% 38784) (by decide +kernel) (by decide +kernel)

theorem w38784 : Window 38784 38912 (factLit% 38784) (factLit% 38912) :=
  certify 38784 128 (factLit% 38784) (factLit% 38912) (by decide +kernel) (by decide +kernel)

theorem part75 : Window 38400 38912 (factLit% 38400) (factLit% 38912) :=
  join w38400 (join w38528 (join w38656 (w38784)))

end Separation.SquareCheck
