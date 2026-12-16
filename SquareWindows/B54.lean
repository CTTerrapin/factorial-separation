module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w27648 : Window 27648 27776 (factLit% 27648) (factLit% 27776) :=
  certify 27648 128 (factLit% 27648) (factLit% 27776) (by decide +kernel) (by decide +kernel)

theorem w27776 : Window 27776 27904 (factLit% 27776) (factLit% 27904) :=
  certify 27776 128 (factLit% 27776) (factLit% 27904) (by decide +kernel) (by decide +kernel)

theorem w27904 : Window 27904 28032 (factLit% 27904) (factLit% 28032) :=
  certify 27904 128 (factLit% 27904) (factLit% 28032) (by decide +kernel) (by decide +kernel)

theorem w28032 : Window 28032 28160 (factLit% 28032) (factLit% 28160) :=
  certify 28032 128 (factLit% 28032) (factLit% 28160) (by decide +kernel) (by decide +kernel)

theorem part54 : Window 27648 28160 (factLit% 27648) (factLit% 28160) :=
  join w27648 (join w27776 (join w27904 (w28032)))

end Separation.SquareCheck
