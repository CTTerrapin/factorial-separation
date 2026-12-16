module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w18944 : Window 18944 19072 (factLit% 18944) (factLit% 19072) :=
  certify 18944 128 (factLit% 18944) (factLit% 19072) (by decide +kernel) (by decide +kernel)

theorem w19072 : Window 19072 19200 (factLit% 19072) (factLit% 19200) :=
  certify 19072 128 (factLit% 19072) (factLit% 19200) (by decide +kernel) (by decide +kernel)

theorem w19200 : Window 19200 19328 (factLit% 19200) (factLit% 19328) :=
  certify 19200 128 (factLit% 19200) (factLit% 19328) (by decide +kernel) (by decide +kernel)

theorem w19328 : Window 19328 19456 (factLit% 19328) (factLit% 19456) :=
  certify 19328 128 (factLit% 19328) (factLit% 19456) (by decide +kernel) (by decide +kernel)

theorem part37 : Window 18944 19456 (factLit% 18944) (factLit% 19456) :=
  join w18944 (join w19072 (join w19200 (w19328)))

end Separation.SquareCheck
