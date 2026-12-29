module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w40960 : Window 40960 41088 (factLit% 40960) (factLit% 41088) :=
  certify 40960 128 (factLit% 40960) (factLit% 41088) (by decide +kernel) (by decide +kernel)

theorem w41088 : Window 41088 41216 (factLit% 41088) (factLit% 41216) :=
  certify 41088 128 (factLit% 41088) (factLit% 41216) (by decide +kernel) (by decide +kernel)

theorem w41216 : Window 41216 41344 (factLit% 41216) (factLit% 41344) :=
  certify 41216 128 (factLit% 41216) (factLit% 41344) (by decide +kernel) (by decide +kernel)

theorem w41344 : Window 41344 41472 (factLit% 41344) (factLit% 41472) :=
  certify 41344 128 (factLit% 41344) (factLit% 41472) (by decide +kernel) (by decide +kernel)

theorem part80 : Window 40960 41472 (factLit% 40960) (factLit% 41472) :=
  join w40960 (join w41088 (join w41216 (w41344)))

end Separation.SquareCheck
