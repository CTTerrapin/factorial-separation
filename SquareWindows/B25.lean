module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w12800 : Window 12800 12928 (factLit% 12800) (factLit% 12928) :=
  certify 12800 128 (factLit% 12800) (factLit% 12928) (by decide +kernel) (by decide +kernel)

theorem w12928 : Window 12928 13056 (factLit% 12928) (factLit% 13056) :=
  certify 12928 128 (factLit% 12928) (factLit% 13056) (by decide +kernel) (by decide +kernel)

theorem w13056 : Window 13056 13184 (factLit% 13056) (factLit% 13184) :=
  certify 13056 128 (factLit% 13056) (factLit% 13184) (by decide +kernel) (by decide +kernel)

theorem w13184 : Window 13184 13312 (factLit% 13184) (factLit% 13312) :=
  certify 13184 128 (factLit% 13184) (factLit% 13312) (by decide +kernel) (by decide +kernel)

theorem part25 : Window 12800 13312 (factLit% 12800) (factLit% 13312) :=
  join w12800 (join w12928 (join w13056 (w13184)))

end Separation.SquareCheck
