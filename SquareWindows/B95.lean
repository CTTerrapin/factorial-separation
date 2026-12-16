module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w48640 : Window 48640 48768 (factLit% 48640) (factLit% 48768) :=
  certify 48640 128 (factLit% 48640) (factLit% 48768) (by decide +kernel) (by decide +kernel)

theorem w48768 : Window 48768 48896 (factLit% 48768) (factLit% 48896) :=
  certify 48768 128 (factLit% 48768) (factLit% 48896) (by decide +kernel) (by decide +kernel)

theorem w48896 : Window 48896 49024 (factLit% 48896) (factLit% 49024) :=
  certify 48896 128 (factLit% 48896) (factLit% 49024) (by decide +kernel) (by decide +kernel)

theorem w49024 : Window 49024 49152 (factLit% 49024) (factLit% 49152) :=
  certify 49024 128 (factLit% 49024) (factLit% 49152) (by decide +kernel) (by decide +kernel)

theorem part95 : Window 48640 49152 (factLit% 48640) (factLit% 49152) :=
  join w48640 (join w48768 (join w48896 (w49024)))

end Separation.SquareCheck
