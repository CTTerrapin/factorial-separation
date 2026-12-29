module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w9216 : Window 9216 9344 (factLit% 9216) (factLit% 9344) :=
  certify 9216 128 (factLit% 9216) (factLit% 9344) (by decide +kernel) (by decide +kernel)

theorem w9344 : Window 9344 9472 (factLit% 9344) (factLit% 9472) :=
  certify 9344 128 (factLit% 9344) (factLit% 9472) (by decide +kernel) (by decide +kernel)

theorem w9472 : Window 9472 9600 (factLit% 9472) (factLit% 9600) :=
  certify 9472 128 (factLit% 9472) (factLit% 9600) (by decide +kernel) (by decide +kernel)

theorem w9600 : Window 9600 9728 (factLit% 9600) (factLit% 9728) :=
  certify 9600 128 (factLit% 9600) (factLit% 9728) (by decide +kernel) (by decide +kernel)

theorem part18 : Window 9216 9728 (factLit% 9216) (factLit% 9728) :=
  join w9216 (join w9344 (join w9472 (w9600)))

end Separation.SquareCheck
