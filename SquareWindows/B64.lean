module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w32768 : Window 32768 32896 (factLit% 32768) (factLit% 32896) :=
  certify 32768 128 (factLit% 32768) (factLit% 32896) (by decide +kernel) (by decide +kernel)

theorem w32896 : Window 32896 33024 (factLit% 32896) (factLit% 33024) :=
  certify 32896 128 (factLit% 32896) (factLit% 33024) (by decide +kernel) (by decide +kernel)

theorem w33024 : Window 33024 33152 (factLit% 33024) (factLit% 33152) :=
  certify 33024 128 (factLit% 33024) (factLit% 33152) (by decide +kernel) (by decide +kernel)

theorem w33152 : Window 33152 33280 (factLit% 33152) (factLit% 33280) :=
  certify 33152 128 (factLit% 33152) (factLit% 33280) (by decide +kernel) (by decide +kernel)

theorem part64 : Window 32768 33280 (factLit% 32768) (factLit% 33280) :=
  join w32768 (join w32896 (join w33024 (w33152)))

end Separation.SquareCheck
