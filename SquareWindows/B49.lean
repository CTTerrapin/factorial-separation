module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w25088 : Window 25088 25216 (factLit% 25088) (factLit% 25216) :=
  certify 25088 128 (factLit% 25088) (factLit% 25216) (by decide +kernel) (by decide +kernel)

theorem w25216 : Window 25216 25344 (factLit% 25216) (factLit% 25344) :=
  certify 25216 128 (factLit% 25216) (factLit% 25344) (by decide +kernel) (by decide +kernel)

theorem w25344 : Window 25344 25472 (factLit% 25344) (factLit% 25472) :=
  certify 25344 128 (factLit% 25344) (factLit% 25472) (by decide +kernel) (by decide +kernel)

theorem w25472 : Window 25472 25600 (factLit% 25472) (factLit% 25600) :=
  certify 25472 128 (factLit% 25472) (factLit% 25600) (by decide +kernel) (by decide +kernel)

theorem part49 : Window 25088 25600 (factLit% 25088) (factLit% 25600) :=
  join w25088 (join w25216 (join w25344 (w25472)))

end Separation.SquareCheck
