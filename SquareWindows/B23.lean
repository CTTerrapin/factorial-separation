module

public import SquareCheck

@[expose] public section
namespace Separation.SquareCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem w11776 : Window 11776 11904 (factLit% 11776) (factLit% 11904) :=
  certify 11776 128 (factLit% 11776) (factLit% 11904) (by decide +kernel) (by decide +kernel)

theorem w11904 : Window 11904 12032 (factLit% 11904) (factLit% 12032) :=
  certify 11904 128 (factLit% 11904) (factLit% 12032) (by decide +kernel) (by decide +kernel)

theorem w12032 : Window 12032 12160 (factLit% 12032) (factLit% 12160) :=
  certify 12032 128 (factLit% 12032) (factLit% 12160) (by decide +kernel) (by decide +kernel)

theorem w12160 : Window 12160 12288 (factLit% 12160) (factLit% 12288) :=
  certify 12160 128 (factLit% 12160) (factLit% 12288) (by decide +kernel) (by decide +kernel)

theorem part23 : Window 11776 12288 (factLit% 11776) (factLit% 12288) :=
  join w11776 (join w11904 (join w12032 (w12160)))

end Separation.SquareCheck
