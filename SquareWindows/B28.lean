module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w14336 : Window 14336 14464 (factLit% 14336) (factLit% 14464) :=
  certify 14336 128 (factLit% 14336) (factLit% 14464) (by decide +kernel) (by decide +kernel)

theorem w14464 : Window 14464 14592 (factLit% 14464) (factLit% 14592) :=
  certify 14464 128 (factLit% 14464) (factLit% 14592) (by decide +kernel) (by decide +kernel)

theorem w14592 : Window 14592 14720 (factLit% 14592) (factLit% 14720) :=
  certify 14592 128 (factLit% 14592) (factLit% 14720) (by decide +kernel) (by decide +kernel)

theorem w14720 : Window 14720 14848 (factLit% 14720) (factLit% 14848) :=
  certify 14720 128 (factLit% 14720) (factLit% 14848) (by decide +kernel) (by decide +kernel)

theorem part28 : Window 14336 14848 (factLit% 14336) (factLit% 14848) :=
  join w14336 (join w14464 (join w14592 (w14720)))

end Separation.SquareCheck
