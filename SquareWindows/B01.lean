module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w512 : Window 512 640 (factLit% 512) (factLit% 640) :=
  certify 512 128 (factLit% 512) (factLit% 640) (by decide +kernel) (by decide +kernel)

theorem w640 : Window 640 768 (factLit% 640) (factLit% 768) :=
  certify 640 128 (factLit% 640) (factLit% 768) (by decide +kernel) (by decide +kernel)

theorem w768 : Window 768 896 (factLit% 768) (factLit% 896) :=
  certify 768 128 (factLit% 768) (factLit% 896) (by decide +kernel) (by decide +kernel)

theorem w896 : Window 896 1024 (factLit% 896) (factLit% 1024) :=
  certify 896 128 (factLit% 896) (factLit% 1024) (by decide +kernel) (by decide +kernel)

theorem part1 : Window 512 1024 (factLit% 512) (factLit% 1024) :=
  join w512 (join w640 (join w768 (w896)))

end Separation.SquareCheck
