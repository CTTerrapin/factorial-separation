module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w45056 : Window 45056 45184 (factLit% 45056) (factLit% 45184) :=
  certify 45056 128 (factLit% 45056) (factLit% 45184) (by decide +kernel) (by decide +kernel)

theorem w45184 : Window 45184 45312 (factLit% 45184) (factLit% 45312) :=
  certify 45184 128 (factLit% 45184) (factLit% 45312) (by decide +kernel) (by decide +kernel)

theorem w45312 : Window 45312 45440 (factLit% 45312) (factLit% 45440) :=
  certify 45312 128 (factLit% 45312) (factLit% 45440) (by decide +kernel) (by decide +kernel)

theorem w45440 : Window 45440 45568 (factLit% 45440) (factLit% 45568) :=
  certify 45440 128 (factLit% 45440) (factLit% 45568) (by decide +kernel) (by decide +kernel)

theorem part88 : Window 45056 45568 (factLit% 45056) (factLit% 45568) :=
  join w45056 (join w45184 (join w45312 (w45440)))

end Separation.SquareCheck
