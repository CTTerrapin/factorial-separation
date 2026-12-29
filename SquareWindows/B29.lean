module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w14848 : Window 14848 14976 (factLit% 14848) (factLit% 14976) :=
  certify 14848 128 (factLit% 14848) (factLit% 14976) (by decide +kernel) (by decide +kernel)

theorem w14976 : Window 14976 15104 (factLit% 14976) (factLit% 15104) :=
  certify 14976 128 (factLit% 14976) (factLit% 15104) (by decide +kernel) (by decide +kernel)

theorem w15104 : Window 15104 15232 (factLit% 15104) (factLit% 15232) :=
  certify 15104 128 (factLit% 15104) (factLit% 15232) (by decide +kernel) (by decide +kernel)

theorem w15232 : Window 15232 15360 (factLit% 15232) (factLit% 15360) :=
  certify 15232 128 (factLit% 15232) (factLit% 15360) (by decide +kernel) (by decide +kernel)

theorem part29 : Window 14848 15360 (factLit% 14848) (factLit% 15360) :=
  join w14848 (join w14976 (join w15104 (w15232)))

end Separation.SquareCheck
