module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w29696 : Window 29696 29824 (factLit% 29696) (factLit% 29824) :=
  certify 29696 128 (factLit% 29696) (factLit% 29824) (by decide +kernel) (by decide +kernel)

theorem w29824 : Window 29824 29952 (factLit% 29824) (factLit% 29952) :=
  certify 29824 128 (factLit% 29824) (factLit% 29952) (by decide +kernel) (by decide +kernel)

theorem w29952 : Window 29952 30080 (factLit% 29952) (factLit% 30080) :=
  certify 29952 128 (factLit% 29952) (factLit% 30080) (by decide +kernel) (by decide +kernel)

theorem w30080 : Window 30080 30208 (factLit% 30080) (factLit% 30208) :=
  certify 30080 128 (factLit% 30080) (factLit% 30208) (by decide +kernel) (by decide +kernel)

theorem part58 : Window 29696 30208 (factLit% 29696) (factLit% 30208) :=
  join w29696 (join w29824 (join w29952 (w30080)))

end Separation.SquareCheck
