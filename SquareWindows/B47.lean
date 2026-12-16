module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w24064 : Window 24064 24192 (factLit% 24064) (factLit% 24192) :=
  certify 24064 128 (factLit% 24064) (factLit% 24192) (by decide +kernel) (by decide +kernel)

theorem w24192 : Window 24192 24320 (factLit% 24192) (factLit% 24320) :=
  certify 24192 128 (factLit% 24192) (factLit% 24320) (by decide +kernel) (by decide +kernel)

theorem w24320 : Window 24320 24448 (factLit% 24320) (factLit% 24448) :=
  certify 24320 128 (factLit% 24320) (factLit% 24448) (by decide +kernel) (by decide +kernel)

theorem w24448 : Window 24448 24576 (factLit% 24448) (factLit% 24576) :=
  certify 24448 128 (factLit% 24448) (factLit% 24576) (by decide +kernel) (by decide +kernel)

theorem part47 : Window 24064 24576 (factLit% 24064) (factLit% 24576) :=
  join w24064 (join w24192 (join w24320 (w24448)))

end Separation.SquareCheck
