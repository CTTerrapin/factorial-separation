module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w33792 : Window 33792 33920 (factLit% 33792) (factLit% 33920) :=
  certify 33792 128 (factLit% 33792) (factLit% 33920) (by decide +kernel) (by decide +kernel)

theorem w33920 : Window 33920 34048 (factLit% 33920) (factLit% 34048) :=
  certify 33920 128 (factLit% 33920) (factLit% 34048) (by decide +kernel) (by decide +kernel)

theorem w34048 : Window 34048 34176 (factLit% 34048) (factLit% 34176) :=
  certify 34048 128 (factLit% 34048) (factLit% 34176) (by decide +kernel) (by decide +kernel)

theorem w34176 : Window 34176 34304 (factLit% 34176) (factLit% 34304) :=
  certify 34176 128 (factLit% 34176) (factLit% 34304) (by decide +kernel) (by decide +kernel)

theorem part66 : Window 33792 34304 (factLit% 33792) (factLit% 34304) :=
  join w33792 (join w33920 (join w34048 (w34176)))

end Separation.SquareCheck
