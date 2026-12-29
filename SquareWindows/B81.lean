module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w41472 : Window 41472 41600 (factLit% 41472) (factLit% 41600) :=
  certify 41472 128 (factLit% 41472) (factLit% 41600) (by decide +kernel) (by decide +kernel)

theorem w41600 : Window 41600 41728 (factLit% 41600) (factLit% 41728) :=
  certify 41600 128 (factLit% 41600) (factLit% 41728) (by decide +kernel) (by decide +kernel)

theorem w41728 : Window 41728 41856 (factLit% 41728) (factLit% 41856) :=
  certify 41728 128 (factLit% 41728) (factLit% 41856) (by decide +kernel) (by decide +kernel)

theorem w41856 : Window 41856 41984 (factLit% 41856) (factLit% 41984) :=
  certify 41856 128 (factLit% 41856) (factLit% 41984) (by decide +kernel) (by decide +kernel)

theorem part81 : Window 41472 41984 (factLit% 41472) (factLit% 41984) :=
  join w41472 (join w41600 (join w41728 (w41856)))

end Separation.SquareCheck
