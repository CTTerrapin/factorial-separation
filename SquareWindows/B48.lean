module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w24576 : Window 24576 24704 (factLit% 24576) (factLit% 24704) :=
  certify 24576 128 (factLit% 24576) (factLit% 24704) (by decide +kernel) (by decide +kernel)

theorem w24704 : Window 24704 24832 (factLit% 24704) (factLit% 24832) :=
  certify 24704 128 (factLit% 24704) (factLit% 24832) (by decide +kernel) (by decide +kernel)

theorem w24832 : Window 24832 24960 (factLit% 24832) (factLit% 24960) :=
  certify 24832 128 (factLit% 24832) (factLit% 24960) (by decide +kernel) (by decide +kernel)

theorem w24960 : Window 24960 25088 (factLit% 24960) (factLit% 25088) :=
  certify 24960 128 (factLit% 24960) (factLit% 25088) (by decide +kernel) (by decide +kernel)

theorem part48 : Window 24576 25088 (factLit% 24576) (factLit% 25088) :=
  join w24576 (join w24704 (join w24832 (w24960)))

end Separation.SquareCheck
