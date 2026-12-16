module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w28672 : Window 28672 28800 (factLit% 28672) (factLit% 28800) :=
  certify 28672 128 (factLit% 28672) (factLit% 28800) (by decide +kernel) (by decide +kernel)

theorem w28800 : Window 28800 28928 (factLit% 28800) (factLit% 28928) :=
  certify 28800 128 (factLit% 28800) (factLit% 28928) (by decide +kernel) (by decide +kernel)

theorem w28928 : Window 28928 29056 (factLit% 28928) (factLit% 29056) :=
  certify 28928 128 (factLit% 28928) (factLit% 29056) (by decide +kernel) (by decide +kernel)

theorem w29056 : Window 29056 29184 (factLit% 29056) (factLit% 29184) :=
  certify 29056 128 (factLit% 29056) (factLit% 29184) (by decide +kernel) (by decide +kernel)

theorem part56 : Window 28672 29184 (factLit% 28672) (factLit% 29184) :=
  join w28672 (join w28800 (join w28928 (w29056)))

end Separation.SquareCheck
