module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w30208 : Window 30208 30336 (factLit% 30208) (factLit% 30336) :=
  certify 30208 128 (factLit% 30208) (factLit% 30336) (by decide +kernel) (by decide +kernel)

theorem w30336 : Window 30336 30464 (factLit% 30336) (factLit% 30464) :=
  certify 30336 128 (factLit% 30336) (factLit% 30464) (by decide +kernel) (by decide +kernel)

theorem w30464 : Window 30464 30592 (factLit% 30464) (factLit% 30592) :=
  certify 30464 128 (factLit% 30464) (factLit% 30592) (by decide +kernel) (by decide +kernel)

theorem w30592 : Window 30592 30720 (factLit% 30592) (factLit% 30720) :=
  certify 30592 128 (factLit% 30592) (factLit% 30720) (by decide +kernel) (by decide +kernel)

theorem part59 : Window 30208 30720 (factLit% 30208) (factLit% 30720) :=
  join w30208 (join w30336 (join w30464 (w30592)))

end Separation.SquareCheck
