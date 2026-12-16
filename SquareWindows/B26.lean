module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w13312 : Window 13312 13440 (factLit% 13312) (factLit% 13440) :=
  certify 13312 128 (factLit% 13312) (factLit% 13440) (by decide +kernel) (by decide +kernel)

theorem w13440 : Window 13440 13568 (factLit% 13440) (factLit% 13568) :=
  certify 13440 128 (factLit% 13440) (factLit% 13568) (by decide +kernel) (by decide +kernel)

theorem w13568 : Window 13568 13696 (factLit% 13568) (factLit% 13696) :=
  certify 13568 128 (factLit% 13568) (factLit% 13696) (by decide +kernel) (by decide +kernel)

theorem w13696 : Window 13696 13824 (factLit% 13696) (factLit% 13824) :=
  certify 13696 128 (factLit% 13696) (factLit% 13824) (by decide +kernel) (by decide +kernel)

theorem part26 : Window 13312 13824 (factLit% 13312) (factLit% 13824) :=
  join w13312 (join w13440 (join w13568 (w13696)))

end Separation.SquareCheck
