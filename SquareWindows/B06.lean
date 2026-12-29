module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w3072 : Window 3072 3200 (factLit% 3072) (factLit% 3200) :=
  certify 3072 128 (factLit% 3072) (factLit% 3200) (by decide +kernel) (by decide +kernel)

theorem w3200 : Window 3200 3328 (factLit% 3200) (factLit% 3328) :=
  certify 3200 128 (factLit% 3200) (factLit% 3328) (by decide +kernel) (by decide +kernel)

theorem w3328 : Window 3328 3456 (factLit% 3328) (factLit% 3456) :=
  certify 3328 128 (factLit% 3328) (factLit% 3456) (by decide +kernel) (by decide +kernel)

theorem w3456 : Window 3456 3584 (factLit% 3456) (factLit% 3584) :=
  certify 3456 128 (factLit% 3456) (factLit% 3584) (by decide +kernel) (by decide +kernel)

theorem part6 : Window 3072 3584 (factLit% 3072) (factLit% 3584) :=
  join w3072 (join w3200 (join w3328 (w3456)))

end Separation.SquareCheck
