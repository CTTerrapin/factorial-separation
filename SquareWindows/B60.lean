module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w30720 : Window 30720 30848 (factLit% 30720) (factLit% 30848) :=
  certify 30720 128 (factLit% 30720) (factLit% 30848) (by decide +kernel) (by decide +kernel)

theorem w30848 : Window 30848 30976 (factLit% 30848) (factLit% 30976) :=
  certify 30848 128 (factLit% 30848) (factLit% 30976) (by decide +kernel) (by decide +kernel)

theorem w30976 : Window 30976 31104 (factLit% 30976) (factLit% 31104) :=
  certify 30976 128 (factLit% 30976) (factLit% 31104) (by decide +kernel) (by decide +kernel)

theorem w31104 : Window 31104 31232 (factLit% 31104) (factLit% 31232) :=
  certify 31104 128 (factLit% 31104) (factLit% 31232) (by decide +kernel) (by decide +kernel)

theorem part60 : Window 30720 31232 (factLit% 30720) (factLit% 31232) :=
  join w30720 (join w30848 (join w30976 (w31104)))

end Separation.SquareCheck
