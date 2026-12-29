module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w11264 : Window 11264 11392 (factLit% 11264) (factLit% 11392) :=
  certify 11264 128 (factLit% 11264) (factLit% 11392) (by decide +kernel) (by decide +kernel)

theorem w11392 : Window 11392 11520 (factLit% 11392) (factLit% 11520) :=
  certify 11392 128 (factLit% 11392) (factLit% 11520) (by decide +kernel) (by decide +kernel)

theorem w11520 : Window 11520 11648 (factLit% 11520) (factLit% 11648) :=
  certify 11520 128 (factLit% 11520) (factLit% 11648) (by decide +kernel) (by decide +kernel)

theorem w11648 : Window 11648 11776 (factLit% 11648) (factLit% 11776) :=
  certify 11648 128 (factLit% 11648) (factLit% 11776) (by decide +kernel) (by decide +kernel)

theorem part22 : Window 11264 11776 (factLit% 11264) (factLit% 11776) :=
  join w11264 (join w11392 (join w11520 (w11648)))

end Separation.SquareCheck
