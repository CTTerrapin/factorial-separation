module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w7680 : Window 7680 7808 (factLit% 7680) (factLit% 7808) :=
  certify 7680 128 (factLit% 7680) (factLit% 7808) (by decide +kernel) (by decide +kernel)

theorem w7808 : Window 7808 7936 (factLit% 7808) (factLit% 7936) :=
  certify 7808 128 (factLit% 7808) (factLit% 7936) (by decide +kernel) (by decide +kernel)

theorem w7936 : Window 7936 8064 (factLit% 7936) (factLit% 8064) :=
  certify 7936 128 (factLit% 7936) (factLit% 8064) (by decide +kernel) (by decide +kernel)

theorem w8064 : Window 8064 8192 (factLit% 8064) (factLit% 8192) :=
  certify 8064 128 (factLit% 8064) (factLit% 8192) (by decide +kernel) (by decide +kernel)

theorem part15 : Window 7680 8192 (factLit% 7680) (factLit% 8192) :=
  join w7680 (join w7808 (join w7936 (w8064)))

end Separation.SquareCheck
