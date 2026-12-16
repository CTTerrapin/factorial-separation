module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w5632 : Window 5632 5760 (factLit% 5632) (factLit% 5760) :=
  certify 5632 128 (factLit% 5632) (factLit% 5760) (by decide +kernel) (by decide +kernel)

theorem w5760 : Window 5760 5888 (factLit% 5760) (factLit% 5888) :=
  certify 5760 128 (factLit% 5760) (factLit% 5888) (by decide +kernel) (by decide +kernel)

theorem w5888 : Window 5888 6016 (factLit% 5888) (factLit% 6016) :=
  certify 5888 128 (factLit% 5888) (factLit% 6016) (by decide +kernel) (by decide +kernel)

theorem w6016 : Window 6016 6144 (factLit% 6016) (factLit% 6144) :=
  certify 6016 128 (factLit% 6016) (factLit% 6144) (by decide +kernel) (by decide +kernel)

theorem part11 : Window 5632 6144 (factLit% 5632) (factLit% 6144) :=
  join w5632 (join w5760 (join w5888 (w6016)))

end Separation.SquareCheck
