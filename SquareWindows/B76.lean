module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w38912 : Window 38912 39040 (factLit% 38912) (factLit% 39040) :=
  certify 38912 128 (factLit% 38912) (factLit% 39040) (by decide +kernel) (by decide +kernel)

theorem w39040 : Window 39040 39168 (factLit% 39040) (factLit% 39168) :=
  certify 39040 128 (factLit% 39040) (factLit% 39168) (by decide +kernel) (by decide +kernel)

theorem w39168 : Window 39168 39296 (factLit% 39168) (factLit% 39296) :=
  certify 39168 128 (factLit% 39168) (factLit% 39296) (by decide +kernel) (by decide +kernel)

theorem w39296 : Window 39296 39424 (factLit% 39296) (factLit% 39424) :=
  certify 39296 128 (factLit% 39296) (factLit% 39424) (by decide +kernel) (by decide +kernel)

theorem part76 : Window 38912 39424 (factLit% 38912) (factLit% 39424) :=
  join w38912 (join w39040 (join w39168 (w39296)))

end Separation.SquareCheck
