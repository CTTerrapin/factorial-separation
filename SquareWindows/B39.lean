module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w19968 : Window 19968 20096 (factLit% 19968) (factLit% 20096) :=
  certify 19968 128 (factLit% 19968) (factLit% 20096) (by decide +kernel) (by decide +kernel)

theorem w20096 : Window 20096 20224 (factLit% 20096) (factLit% 20224) :=
  certify 20096 128 (factLit% 20096) (factLit% 20224) (by decide +kernel) (by decide +kernel)

theorem w20224 : Window 20224 20352 (factLit% 20224) (factLit% 20352) :=
  certify 20224 128 (factLit% 20224) (factLit% 20352) (by decide +kernel) (by decide +kernel)

theorem w20352 : Window 20352 20480 (factLit% 20352) (factLit% 20480) :=
  certify 20352 128 (factLit% 20352) (factLit% 20480) (by decide +kernel) (by decide +kernel)

theorem part39 : Window 19968 20480 (factLit% 19968) (factLit% 20480) :=
  join w19968 (join w20096 (join w20224 (w20352)))

end Separation.SquareCheck
