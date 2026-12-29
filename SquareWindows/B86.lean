module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w44032 : Window 44032 44160 (factLit% 44032) (factLit% 44160) :=
  certify 44032 128 (factLit% 44032) (factLit% 44160) (by decide +kernel) (by decide +kernel)

theorem w44160 : Window 44160 44288 (factLit% 44160) (factLit% 44288) :=
  certify 44160 128 (factLit% 44160) (factLit% 44288) (by decide +kernel) (by decide +kernel)

theorem w44288 : Window 44288 44416 (factLit% 44288) (factLit% 44416) :=
  certify 44288 128 (factLit% 44288) (factLit% 44416) (by decide +kernel) (by decide +kernel)

theorem w44416 : Window 44416 44544 (factLit% 44416) (factLit% 44544) :=
  certify 44416 128 (factLit% 44416) (factLit% 44544) (by decide +kernel) (by decide +kernel)

theorem part86 : Window 44032 44544 (factLit% 44032) (factLit% 44544) :=
  join w44032 (join w44160 (join w44288 (w44416)))

end Separation.SquareCheck
