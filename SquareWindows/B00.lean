module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w8 : Window 8 128 (factLit% 8) (factLit% 128) :=
  certify 8 120 (factLit% 8) (factLit% 128) (by decide +kernel) (by decide +kernel)

theorem w128 : Window 128 256 (factLit% 128) (factLit% 256) :=
  certify 128 128 (factLit% 128) (factLit% 256) (by decide +kernel) (by decide +kernel)

theorem w256 : Window 256 384 (factLit% 256) (factLit% 384) :=
  certify 256 128 (factLit% 256) (factLit% 384) (by decide +kernel) (by decide +kernel)

theorem w384 : Window 384 512 (factLit% 384) (factLit% 512) :=
  certify 384 128 (factLit% 384) (factLit% 512) (by decide +kernel) (by decide +kernel)

theorem part0 : Window 8 512 (factLit% 8) (factLit% 512) :=
  join w8 (join w128 (join w256 (w384)))

end Separation.SquareCheck
