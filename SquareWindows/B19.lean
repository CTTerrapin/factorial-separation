module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w9728 : Window 9728 9856 (factLit% 9728) (factLit% 9856) :=
  certify 9728 128 (factLit% 9728) (factLit% 9856) (by decide +kernel) (by decide +kernel)

theorem w9856 : Window 9856 9984 (factLit% 9856) (factLit% 9984) :=
  certify 9856 128 (factLit% 9856) (factLit% 9984) (by decide +kernel) (by decide +kernel)

theorem w9984 : Window 9984 10112 (factLit% 9984) (factLit% 10112) :=
  certify 9984 128 (factLit% 9984) (factLit% 10112) (by decide +kernel) (by decide +kernel)

theorem w10112 : Window 10112 10240 (factLit% 10112) (factLit% 10240) :=
  certify 10112 128 (factLit% 10112) (factLit% 10240) (by decide +kernel) (by decide +kernel)

theorem part19 : Window 9728 10240 (factLit% 9728) (factLit% 10240) :=
  join w9728 (join w9856 (join w9984 (w10112)))

end Separation.SquareCheck
