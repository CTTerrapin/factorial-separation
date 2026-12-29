module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w22528 : Window 22528 22656 (factLit% 22528) (factLit% 22656) :=
  certify 22528 128 (factLit% 22528) (factLit% 22656) (by decide +kernel) (by decide +kernel)

theorem w22656 : Window 22656 22784 (factLit% 22656) (factLit% 22784) :=
  certify 22656 128 (factLit% 22656) (factLit% 22784) (by decide +kernel) (by decide +kernel)

theorem w22784 : Window 22784 22912 (factLit% 22784) (factLit% 22912) :=
  certify 22784 128 (factLit% 22784) (factLit% 22912) (by decide +kernel) (by decide +kernel)

theorem w22912 : Window 22912 23040 (factLit% 22912) (factLit% 23040) :=
  certify 22912 128 (factLit% 22912) (factLit% 23040) (by decide +kernel) (by decide +kernel)

theorem part44 : Window 22528 23040 (factLit% 22528) (factLit% 23040) :=
  join w22528 (join w22656 (join w22784 (w22912)))

end Separation.SquareCheck
