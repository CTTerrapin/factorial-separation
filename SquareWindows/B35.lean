module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w17920 : Window 17920 18048 (factLit% 17920) (factLit% 18048) :=
  certify 17920 128 (factLit% 17920) (factLit% 18048) (by decide +kernel) (by decide +kernel)

theorem w18048 : Window 18048 18176 (factLit% 18048) (factLit% 18176) :=
  certify 18048 128 (factLit% 18048) (factLit% 18176) (by decide +kernel) (by decide +kernel)

theorem w18176 : Window 18176 18304 (factLit% 18176) (factLit% 18304) :=
  certify 18176 128 (factLit% 18176) (factLit% 18304) (by decide +kernel) (by decide +kernel)

theorem w18304 : Window 18304 18432 (factLit% 18304) (factLit% 18432) :=
  certify 18304 128 (factLit% 18304) (factLit% 18432) (by decide +kernel) (by decide +kernel)

theorem part35 : Window 17920 18432 (factLit% 17920) (factLit% 18432) :=
  join w17920 (join w18048 (join w18176 (w18304)))

end Separation.SquareCheck
