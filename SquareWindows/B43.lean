module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w22016 : Window 22016 22144 (factLit% 22016) (factLit% 22144) :=
  certify 22016 128 (factLit% 22016) (factLit% 22144) (by decide +kernel) (by decide +kernel)

theorem w22144 : Window 22144 22272 (factLit% 22144) (factLit% 22272) :=
  certify 22144 128 (factLit% 22144) (factLit% 22272) (by decide +kernel) (by decide +kernel)

theorem w22272 : Window 22272 22400 (factLit% 22272) (factLit% 22400) :=
  certify 22272 128 (factLit% 22272) (factLit% 22400) (by decide +kernel) (by decide +kernel)

theorem w22400 : Window 22400 22528 (factLit% 22400) (factLit% 22528) :=
  certify 22400 128 (factLit% 22400) (factLit% 22528) (by decide +kernel) (by decide +kernel)

theorem part43 : Window 22016 22528 (factLit% 22016) (factLit% 22528) :=
  join w22016 (join w22144 (join w22272 (w22400)))

end Separation.SquareCheck
