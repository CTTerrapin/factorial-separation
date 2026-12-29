module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w39424 : Window 39424 39552 (factLit% 39424) (factLit% 39552) :=
  certify 39424 128 (factLit% 39424) (factLit% 39552) (by decide +kernel) (by decide +kernel)

theorem w39552 : Window 39552 39680 (factLit% 39552) (factLit% 39680) :=
  certify 39552 128 (factLit% 39552) (factLit% 39680) (by decide +kernel) (by decide +kernel)

theorem w39680 : Window 39680 39808 (factLit% 39680) (factLit% 39808) :=
  certify 39680 128 (factLit% 39680) (factLit% 39808) (by decide +kernel) (by decide +kernel)

theorem w39808 : Window 39808 39936 (factLit% 39808) (factLit% 39936) :=
  certify 39808 128 (factLit% 39808) (factLit% 39936) (by decide +kernel) (by decide +kernel)

theorem part77 : Window 39424 39936 (factLit% 39424) (factLit% 39936) :=
  join w39424 (join w39552 (join w39680 (w39808)))

end Separation.SquareCheck
