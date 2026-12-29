module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w43520 : Window 43520 43648 (factLit% 43520) (factLit% 43648) :=
  certify 43520 128 (factLit% 43520) (factLit% 43648) (by decide +kernel) (by decide +kernel)

theorem w43648 : Window 43648 43776 (factLit% 43648) (factLit% 43776) :=
  certify 43648 128 (factLit% 43648) (factLit% 43776) (by decide +kernel) (by decide +kernel)

theorem w43776 : Window 43776 43904 (factLit% 43776) (factLit% 43904) :=
  certify 43776 128 (factLit% 43776) (factLit% 43904) (by decide +kernel) (by decide +kernel)

theorem w43904 : Window 43904 44032 (factLit% 43904) (factLit% 44032) :=
  certify 43904 128 (factLit% 43904) (factLit% 44032) (by decide +kernel) (by decide +kernel)

theorem part85 : Window 43520 44032 (factLit% 43520) (factLit% 44032) :=
  join w43520 (join w43648 (join w43776 (w43904)))

end Separation.SquareCheck
