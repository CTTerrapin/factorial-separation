module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w35840 : Window 35840 35968 (factLit% 35840) (factLit% 35968) :=
  certify 35840 128 (factLit% 35840) (factLit% 35968) (by decide +kernel) (by decide +kernel)

theorem w35968 : Window 35968 36096 (factLit% 35968) (factLit% 36096) :=
  certify 35968 128 (factLit% 35968) (factLit% 36096) (by decide +kernel) (by decide +kernel)

theorem w36096 : Window 36096 36224 (factLit% 36096) (factLit% 36224) :=
  certify 36096 128 (factLit% 36096) (factLit% 36224) (by decide +kernel) (by decide +kernel)

theorem w36224 : Window 36224 36352 (factLit% 36224) (factLit% 36352) :=
  certify 36224 128 (factLit% 36224) (factLit% 36352) (by decide +kernel) (by decide +kernel)

theorem part70 : Window 35840 36352 (factLit% 35840) (factLit% 36352) :=
  join w35840 (join w35968 (join w36096 (w36224)))

end Separation.SquareCheck
