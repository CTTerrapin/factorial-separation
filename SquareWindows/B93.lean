module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w47616 : Window 47616 47744 (factLit% 47616) (factLit% 47744) :=
  certify 47616 128 (factLit% 47616) (factLit% 47744) (by decide +kernel) (by decide +kernel)

theorem w47744 : Window 47744 47872 (factLit% 47744) (factLit% 47872) :=
  certify 47744 128 (factLit% 47744) (factLit% 47872) (by decide +kernel) (by decide +kernel)

theorem w47872 : Window 47872 48000 (factLit% 47872) (factLit% 48000) :=
  certify 47872 128 (factLit% 47872) (factLit% 48000) (by decide +kernel) (by decide +kernel)

theorem w48000 : Window 48000 48128 (factLit% 48000) (factLit% 48128) :=
  certify 48000 128 (factLit% 48000) (factLit% 48128) (by decide +kernel) (by decide +kernel)

theorem part93 : Window 47616 48128 (factLit% 47616) (factLit% 48128) :=
  join w47616 (join w47744 (join w47872 (w48000)))

end Separation.SquareCheck
