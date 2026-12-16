module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w35328 : Window 35328 35456 (factLit% 35328) (factLit% 35456) :=
  certify 35328 128 (factLit% 35328) (factLit% 35456) (by decide +kernel) (by decide +kernel)

theorem w35456 : Window 35456 35584 (factLit% 35456) (factLit% 35584) :=
  certify 35456 128 (factLit% 35456) (factLit% 35584) (by decide +kernel) (by decide +kernel)

theorem w35584 : Window 35584 35712 (factLit% 35584) (factLit% 35712) :=
  certify 35584 128 (factLit% 35584) (factLit% 35712) (by decide +kernel) (by decide +kernel)

theorem w35712 : Window 35712 35840 (factLit% 35712) (factLit% 35840) :=
  certify 35712 128 (factLit% 35712) (factLit% 35840) (by decide +kernel) (by decide +kernel)

theorem part69 : Window 35328 35840 (factLit% 35328) (factLit% 35840) :=
  join w35328 (join w35456 (join w35584 (w35712)))

end Separation.SquareCheck
