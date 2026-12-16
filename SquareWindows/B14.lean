module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w7168 : Window 7168 7296 (factLit% 7168) (factLit% 7296) :=
  certify 7168 128 (factLit% 7168) (factLit% 7296) (by decide +kernel) (by decide +kernel)

theorem w7296 : Window 7296 7424 (factLit% 7296) (factLit% 7424) :=
  certify 7296 128 (factLit% 7296) (factLit% 7424) (by decide +kernel) (by decide +kernel)

theorem w7424 : Window 7424 7552 (factLit% 7424) (factLit% 7552) :=
  certify 7424 128 (factLit% 7424) (factLit% 7552) (by decide +kernel) (by decide +kernel)

theorem w7552 : Window 7552 7680 (factLit% 7552) (factLit% 7680) :=
  certify 7552 128 (factLit% 7552) (factLit% 7680) (by decide +kernel) (by decide +kernel)

theorem part14 : Window 7168 7680 (factLit% 7168) (factLit% 7680) :=
  join w7168 (join w7296 (join w7424 (w7552)))

end Separation.SquareCheck
