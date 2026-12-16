module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w5120 : Window 5120 5248 (factLit% 5120) (factLit% 5248) :=
  certify 5120 128 (factLit% 5120) (factLit% 5248) (by decide +kernel) (by decide +kernel)

theorem w5248 : Window 5248 5376 (factLit% 5248) (factLit% 5376) :=
  certify 5248 128 (factLit% 5248) (factLit% 5376) (by decide +kernel) (by decide +kernel)

theorem w5376 : Window 5376 5504 (factLit% 5376) (factLit% 5504) :=
  certify 5376 128 (factLit% 5376) (factLit% 5504) (by decide +kernel) (by decide +kernel)

theorem w5504 : Window 5504 5632 (factLit% 5504) (factLit% 5632) :=
  certify 5504 128 (factLit% 5504) (factLit% 5632) (by decide +kernel) (by decide +kernel)

theorem part10 : Window 5120 5632 (factLit% 5120) (factLit% 5632) :=
  join w5120 (join w5248 (join w5376 (w5504)))

end Separation.SquareCheck
