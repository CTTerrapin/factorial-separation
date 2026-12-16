module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w43008 : Window 43008 43136 (factLit% 43008) (factLit% 43136) :=
  certify 43008 128 (factLit% 43008) (factLit% 43136) (by decide +kernel) (by decide +kernel)

theorem w43136 : Window 43136 43264 (factLit% 43136) (factLit% 43264) :=
  certify 43136 128 (factLit% 43136) (factLit% 43264) (by decide +kernel) (by decide +kernel)

theorem w43264 : Window 43264 43392 (factLit% 43264) (factLit% 43392) :=
  certify 43264 128 (factLit% 43264) (factLit% 43392) (by decide +kernel) (by decide +kernel)

theorem w43392 : Window 43392 43520 (factLit% 43392) (factLit% 43520) :=
  certify 43392 128 (factLit% 43392) (factLit% 43520) (by decide +kernel) (by decide +kernel)

theorem part84 : Window 43008 43520 (factLit% 43008) (factLit% 43520) :=
  join w43008 (join w43136 (join w43264 (w43392)))

end Separation.SquareCheck
