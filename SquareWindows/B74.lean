module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w37888 : Window 37888 38016 (factLit% 37888) (factLit% 38016) :=
  certify 37888 128 (factLit% 37888) (factLit% 38016) (by decide +kernel) (by decide +kernel)

theorem w38016 : Window 38016 38144 (factLit% 38016) (factLit% 38144) :=
  certify 38016 128 (factLit% 38016) (factLit% 38144) (by decide +kernel) (by decide +kernel)

theorem w38144 : Window 38144 38272 (factLit% 38144) (factLit% 38272) :=
  certify 38144 128 (factLit% 38144) (factLit% 38272) (by decide +kernel) (by decide +kernel)

theorem w38272 : Window 38272 38400 (factLit% 38272) (factLit% 38400) :=
  certify 38272 128 (factLit% 38272) (factLit% 38400) (by decide +kernel) (by decide +kernel)

theorem part74 : Window 37888 38400 (factLit% 37888) (factLit% 38400) :=
  join w37888 (join w38016 (join w38144 (w38272)))

end Separation.SquareCheck
