module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w46592 : Window 46592 46720 (factLit% 46592) (factLit% 46720) :=
  certify 46592 128 (factLit% 46592) (factLit% 46720) (by decide +kernel) (by decide +kernel)

theorem w46720 : Window 46720 46848 (factLit% 46720) (factLit% 46848) :=
  certify 46720 128 (factLit% 46720) (factLit% 46848) (by decide +kernel) (by decide +kernel)

theorem w46848 : Window 46848 46976 (factLit% 46848) (factLit% 46976) :=
  certify 46848 128 (factLit% 46848) (factLit% 46976) (by decide +kernel) (by decide +kernel)

theorem w46976 : Window 46976 47104 (factLit% 46976) (factLit% 47104) :=
  certify 46976 128 (factLit% 46976) (factLit% 47104) (by decide +kernel) (by decide +kernel)

theorem part91 : Window 46592 47104 (factLit% 46592) (factLit% 47104) :=
  join w46592 (join w46720 (join w46848 (w46976)))

end Separation.SquareCheck
