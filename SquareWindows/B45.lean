module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w23040 : Window 23040 23168 (factLit% 23040) (factLit% 23168) :=
  certify 23040 128 (factLit% 23040) (factLit% 23168) (by decide +kernel) (by decide +kernel)

theorem w23168 : Window 23168 23296 (factLit% 23168) (factLit% 23296) :=
  certify 23168 128 (factLit% 23168) (factLit% 23296) (by decide +kernel) (by decide +kernel)

theorem w23296 : Window 23296 23424 (factLit% 23296) (factLit% 23424) :=
  certify 23296 128 (factLit% 23296) (factLit% 23424) (by decide +kernel) (by decide +kernel)

theorem w23424 : Window 23424 23552 (factLit% 23424) (factLit% 23552) :=
  certify 23424 128 (factLit% 23424) (factLit% 23552) (by decide +kernel) (by decide +kernel)

theorem part45 : Window 23040 23552 (factLit% 23040) (factLit% 23552) :=
  join w23040 (join w23168 (join w23296 (w23424)))

end Separation.SquareCheck
