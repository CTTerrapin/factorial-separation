module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w41984 : Window 41984 42112 (factLit% 41984) (factLit% 42112) :=
  certify 41984 128 (factLit% 41984) (factLit% 42112) (by decide +kernel) (by decide +kernel)

theorem w42112 : Window 42112 42240 (factLit% 42112) (factLit% 42240) :=
  certify 42112 128 (factLit% 42112) (factLit% 42240) (by decide +kernel) (by decide +kernel)

theorem w42240 : Window 42240 42368 (factLit% 42240) (factLit% 42368) :=
  certify 42240 128 (factLit% 42240) (factLit% 42368) (by decide +kernel) (by decide +kernel)

theorem w42368 : Window 42368 42496 (factLit% 42368) (factLit% 42496) :=
  certify 42368 128 (factLit% 42368) (factLit% 42496) (by decide +kernel) (by decide +kernel)

theorem part82 : Window 41984 42496 (factLit% 41984) (factLit% 42496) :=
  join w41984 (join w42112 (join w42240 (w42368)))

end Separation.SquareCheck
