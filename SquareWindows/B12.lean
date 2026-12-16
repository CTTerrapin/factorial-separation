module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w6144 : Window 6144 6272 (factLit% 6144) (factLit% 6272) :=
  certify 6144 128 (factLit% 6144) (factLit% 6272) (by decide +kernel) (by decide +kernel)

theorem w6272 : Window 6272 6400 (factLit% 6272) (factLit% 6400) :=
  certify 6272 128 (factLit% 6272) (factLit% 6400) (by decide +kernel) (by decide +kernel)

theorem w6400 : Window 6400 6528 (factLit% 6400) (factLit% 6528) :=
  certify 6400 128 (factLit% 6400) (factLit% 6528) (by decide +kernel) (by decide +kernel)

theorem w6528 : Window 6528 6656 (factLit% 6528) (factLit% 6656) :=
  certify 6528 128 (factLit% 6528) (factLit% 6656) (by decide +kernel) (by decide +kernel)

theorem part12 : Window 6144 6656 (factLit% 6144) (factLit% 6656) :=
  join w6144 (join w6272 (join w6400 (w6528)))

end Separation.SquareCheck
