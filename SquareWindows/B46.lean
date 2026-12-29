module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w23552 : Window 23552 23680 (factLit% 23552) (factLit% 23680) :=
  certify 23552 128 (factLit% 23552) (factLit% 23680) (by decide +kernel) (by decide +kernel)

theorem w23680 : Window 23680 23808 (factLit% 23680) (factLit% 23808) :=
  certify 23680 128 (factLit% 23680) (factLit% 23808) (by decide +kernel) (by decide +kernel)

theorem w23808 : Window 23808 23936 (factLit% 23808) (factLit% 23936) :=
  certify 23808 128 (factLit% 23808) (factLit% 23936) (by decide +kernel) (by decide +kernel)

theorem w23936 : Window 23936 24064 (factLit% 23936) (factLit% 24064) :=
  certify 23936 128 (factLit% 23936) (factLit% 24064) (by decide +kernel) (by decide +kernel)

theorem part46 : Window 23552 24064 (factLit% 23552) (factLit% 24064) :=
  join w23552 (join w23680 (join w23808 (w23936)))

end Separation.SquareCheck
