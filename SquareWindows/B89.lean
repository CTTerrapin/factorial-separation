module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w45568 : Window 45568 45696 (factLit% 45568) (factLit% 45696) :=
  certify 45568 128 (factLit% 45568) (factLit% 45696) (by decide +kernel) (by decide +kernel)

theorem w45696 : Window 45696 45824 (factLit% 45696) (factLit% 45824) :=
  certify 45696 128 (factLit% 45696) (factLit% 45824) (by decide +kernel) (by decide +kernel)

theorem w45824 : Window 45824 45952 (factLit% 45824) (factLit% 45952) :=
  certify 45824 128 (factLit% 45824) (factLit% 45952) (by decide +kernel) (by decide +kernel)

theorem w45952 : Window 45952 46080 (factLit% 45952) (factLit% 46080) :=
  certify 45952 128 (factLit% 45952) (factLit% 46080) (by decide +kernel) (by decide +kernel)

theorem part89 : Window 45568 46080 (factLit% 45568) (factLit% 46080) :=
  join w45568 (join w45696 (join w45824 (w45952)))

end Separation.SquareCheck
