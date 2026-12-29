module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w29184 : Window 29184 29312 (factLit% 29184) (factLit% 29312) :=
  certify 29184 128 (factLit% 29184) (factLit% 29312) (by decide +kernel) (by decide +kernel)

theorem w29312 : Window 29312 29440 (factLit% 29312) (factLit% 29440) :=
  certify 29312 128 (factLit% 29312) (factLit% 29440) (by decide +kernel) (by decide +kernel)

theorem w29440 : Window 29440 29568 (factLit% 29440) (factLit% 29568) :=
  certify 29440 128 (factLit% 29440) (factLit% 29568) (by decide +kernel) (by decide +kernel)

theorem w29568 : Window 29568 29696 (factLit% 29568) (factLit% 29696) :=
  certify 29568 128 (factLit% 29568) (factLit% 29696) (by decide +kernel) (by decide +kernel)

theorem part57 : Window 29184 29696 (factLit% 29184) (factLit% 29696) :=
  join w29184 (join w29312 (join w29440 (w29568)))

end Separation.SquareCheck
