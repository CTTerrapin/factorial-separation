module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w31232 : Window 31232 31360 (factLit% 31232) (factLit% 31360) :=
  certify 31232 128 (factLit% 31232) (factLit% 31360) (by decide +kernel) (by decide +kernel)

theorem w31360 : Window 31360 31488 (factLit% 31360) (factLit% 31488) :=
  certify 31360 128 (factLit% 31360) (factLit% 31488) (by decide +kernel) (by decide +kernel)

theorem w31488 : Window 31488 31616 (factLit% 31488) (factLit% 31616) :=
  certify 31488 128 (factLit% 31488) (factLit% 31616) (by decide +kernel) (by decide +kernel)

theorem w31616 : Window 31616 31744 (factLit% 31616) (factLit% 31744) :=
  certify 31616 128 (factLit% 31616) (factLit% 31744) (by decide +kernel) (by decide +kernel)

theorem part61 : Window 31232 31744 (factLit% 31232) (factLit% 31744) :=
  join w31232 (join w31360 (join w31488 (w31616)))

end Separation.SquareCheck
