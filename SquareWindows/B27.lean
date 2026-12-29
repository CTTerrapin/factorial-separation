module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w13824 : Window 13824 13952 (factLit% 13824) (factLit% 13952) :=
  certify 13824 128 (factLit% 13824) (factLit% 13952) (by decide +kernel) (by decide +kernel)

theorem w13952 : Window 13952 14080 (factLit% 13952) (factLit% 14080) :=
  certify 13952 128 (factLit% 13952) (factLit% 14080) (by decide +kernel) (by decide +kernel)

theorem w14080 : Window 14080 14208 (factLit% 14080) (factLit% 14208) :=
  certify 14080 128 (factLit% 14080) (factLit% 14208) (by decide +kernel) (by decide +kernel)

theorem w14208 : Window 14208 14336 (factLit% 14208) (factLit% 14336) :=
  certify 14208 128 (factLit% 14208) (factLit% 14336) (by decide +kernel) (by decide +kernel)

theorem part27 : Window 13824 14336 (factLit% 13824) (factLit% 14336) :=
  join w13824 (join w13952 (join w14080 (w14208)))

end Separation.SquareCheck
