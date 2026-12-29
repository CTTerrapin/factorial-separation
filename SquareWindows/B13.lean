module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w6656 : Window 6656 6784 (factLit% 6656) (factLit% 6784) :=
  certify 6656 128 (factLit% 6656) (factLit% 6784) (by decide +kernel) (by decide +kernel)

theorem w6784 : Window 6784 6912 (factLit% 6784) (factLit% 6912) :=
  certify 6784 128 (factLit% 6784) (factLit% 6912) (by decide +kernel) (by decide +kernel)

theorem w6912 : Window 6912 7040 (factLit% 6912) (factLit% 7040) :=
  certify 6912 128 (factLit% 6912) (factLit% 7040) (by decide +kernel) (by decide +kernel)

theorem w7040 : Window 7040 7168 (factLit% 7040) (factLit% 7168) :=
  certify 7040 128 (factLit% 7040) (factLit% 7168) (by decide +kernel) (by decide +kernel)

theorem part13 : Window 6656 7168 (factLit% 6656) (factLit% 7168) :=
  join w6656 (join w6784 (join w6912 (w7040)))

end Separation.SquareCheck
