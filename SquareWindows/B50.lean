module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w25600 : Window 25600 25728 (factLit% 25600) (factLit% 25728) :=
  certify 25600 128 (factLit% 25600) (factLit% 25728) (by decide +kernel) (by decide +kernel)

theorem w25728 : Window 25728 25856 (factLit% 25728) (factLit% 25856) :=
  certify 25728 128 (factLit% 25728) (factLit% 25856) (by decide +kernel) (by decide +kernel)

theorem w25856 : Window 25856 25984 (factLit% 25856) (factLit% 25984) :=
  certify 25856 128 (factLit% 25856) (factLit% 25984) (by decide +kernel) (by decide +kernel)

theorem w25984 : Window 25984 26112 (factLit% 25984) (factLit% 26112) :=
  certify 25984 128 (factLit% 25984) (factLit% 26112) (by decide +kernel) (by decide +kernel)

theorem part50 : Window 25600 26112 (factLit% 25600) (factLit% 26112) :=
  join w25600 (join w25728 (join w25856 (w25984)))

end Separation.SquareCheck
