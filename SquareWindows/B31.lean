module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w15872 : Window 15872 16000 (factLit% 15872) (factLit% 16000) :=
  certify 15872 128 (factLit% 15872) (factLit% 16000) (by decide +kernel) (by decide +kernel)

theorem w16000 : Window 16000 16128 (factLit% 16000) (factLit% 16128) :=
  certify 16000 128 (factLit% 16000) (factLit% 16128) (by decide +kernel) (by decide +kernel)

theorem w16128 : Window 16128 16256 (factLit% 16128) (factLit% 16256) :=
  certify 16128 128 (factLit% 16128) (factLit% 16256) (by decide +kernel) (by decide +kernel)

theorem w16256 : Window 16256 16384 (factLit% 16256) (factLit% 16384) :=
  certify 16256 128 (factLit% 16256) (factLit% 16384) (by decide +kernel) (by decide +kernel)

theorem part31 : Window 15872 16384 (factLit% 15872) (factLit% 16384) :=
  join w15872 (join w16000 (join w16128 (w16256)))

end Separation.SquareCheck
