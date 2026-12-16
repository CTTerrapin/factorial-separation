module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w27136 : Window 27136 27264 (factLit% 27136) (factLit% 27264) :=
  certify 27136 128 (factLit% 27136) (factLit% 27264) (by decide +kernel) (by decide +kernel)

theorem w27264 : Window 27264 27392 (factLit% 27264) (factLit% 27392) :=
  certify 27264 128 (factLit% 27264) (factLit% 27392) (by decide +kernel) (by decide +kernel)

theorem w27392 : Window 27392 27520 (factLit% 27392) (factLit% 27520) :=
  certify 27392 128 (factLit% 27392) (factLit% 27520) (by decide +kernel) (by decide +kernel)

theorem w27520 : Window 27520 27648 (factLit% 27520) (factLit% 27648) :=
  certify 27520 128 (factLit% 27520) (factLit% 27648) (by decide +kernel) (by decide +kernel)

theorem part53 : Window 27136 27648 (factLit% 27136) (factLit% 27648) :=
  join w27136 (join w27264 (join w27392 (w27520)))

end Separation.SquareCheck
