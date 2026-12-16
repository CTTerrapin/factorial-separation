module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w46080 : Window 46080 46208 (factLit% 46080) (factLit% 46208) :=
  certify 46080 128 (factLit% 46080) (factLit% 46208) (by decide +kernel) (by decide +kernel)

theorem w46208 : Window 46208 46336 (factLit% 46208) (factLit% 46336) :=
  certify 46208 128 (factLit% 46208) (factLit% 46336) (by decide +kernel) (by decide +kernel)

theorem w46336 : Window 46336 46464 (factLit% 46336) (factLit% 46464) :=
  certify 46336 128 (factLit% 46336) (factLit% 46464) (by decide +kernel) (by decide +kernel)

theorem w46464 : Window 46464 46592 (factLit% 46464) (factLit% 46592) :=
  certify 46464 128 (factLit% 46464) (factLit% 46592) (by decide +kernel) (by decide +kernel)

theorem part90 : Window 46080 46592 (factLit% 46080) (factLit% 46592) :=
  join w46080 (join w46208 (join w46336 (w46464)))

end Separation.SquareCheck
