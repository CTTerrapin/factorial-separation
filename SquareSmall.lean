module

public import SquareWindows.B00
public import SquareWindows.B01
public import SquareWindows.B02
public import SquareWindows.B03
public import SquareWindows.B04
public import SquareWindows.B05
public import SquareWindows.B06
public import SquareWindows.B07
public import SquareWindows.B08
public import SquareWindows.B09
public import SquareWindows.B10
public import SquareWindows.B11
public import SquareWindows.B12
public import SquareWindows.B13
public import SquareWindows.B14
public import SquareWindows.B15
public import SquareWindows.B16
public import SquareWindows.B17
public import SquareWindows.B18
public import SquareWindows.B19
public import SquareWindows.B20
public import SquareWindows.B21
public import SquareWindows.B22
public import SquareWindows.B23
public import SquareWindows.B24
public import SquareWindows.B25
public import SquareWindows.B26
public import SquareWindows.B27
public import SquareWindows.B28
public import SquareWindows.B29
public import SquareWindows.B30
public import SquareWindows.B31
public import SquareWindows.B32
public import SquareWindows.B33
public import SquareWindows.B34
public import SquareWindows.B35
public import SquareWindows.B36
public import SquareWindows.B37
public import SquareWindows.B38
public import SquareWindows.B39
public import SquareWindows.B40
public import SquareWindows.B41
public import SquareWindows.B42
public import SquareWindows.B43
public import SquareWindows.B44
public import SquareWindows.B45
public import SquareWindows.B46
public import SquareWindows.B47
public import SquareWindows.B48
public import SquareWindows.B49
public import SquareWindows.B50
public import SquareWindows.B51
public import SquareWindows.B52
public import SquareWindows.B53
public import SquareWindows.B54
public import SquareWindows.B55
public import SquareWindows.B56
public import SquareWindows.B57
public import SquareWindows.B58
public import SquareWindows.B59
public import SquareWindows.B60
public import SquareWindows.B61
public import SquareWindows.B62
public import SquareWindows.B63
public import SquareWindows.B64
public import SquareWindows.B65
public import SquareWindows.B66
public import SquareWindows.B67
public import SquareWindows.B68
public import SquareWindows.B69
public import SquareWindows.B70
public import SquareWindows.B71
public import SquareWindows.B72
public import SquareWindows.B73
public import SquareWindows.B74
public import SquareWindows.B75
public import SquareWindows.B76
public import SquareWindows.B77
public import SquareWindows.B78
public import SquareWindows.B79
public import SquareWindows.B80
public import SquareWindows.B81
public import SquareWindows.B82
public import SquareWindows.B83
public import SquareWindows.B84
public import SquareWindows.B85
public import SquareWindows.B86
public import SquareWindows.B87
public import SquareWindows.B88
public import SquareWindows.B89
public import SquareWindows.B90
public import SquareWindows.B91
public import SquareWindows.B92
public import SquareWindows.B93
public import SquareWindows.B94
public import SquareWindows.B95

@[expose] public section
namespace Separation
open SquareCheck

theorem square_small (n m : ℕ) (h8 : 8 ≤ n) (hn : n < 49152) :
    m^2 + n*n < n.factorial ∨ n.factorial + n*n < m^2 := by
  have result : Window 8 49152 (factLit% 8) (factLit% 49152) :=
    join part0 (join part1 (join part2 (join part3 (join part4 (join part5 (join part6 (join part7 (join part8 (join part9 (join part10 (join part11 (join part12 (join part13 (join part14 (join part15 (join part16 (join part17 (join part18 (join part19 (join part20 (join part21 (join part22 (join part23 (join part24 (join part25 (join part26 (join part27 (join part28 (join part29 (join part30 (join part31 (join part32 (join part33 (join part34 (join part35 (join part36 (join part37 (join part38 (join part39 (join part40 (join part41 (join part42 (join part43 (join part44 (join part45 (join part46 (join part47 (join part48 (join part49 (join part50 (join part51 (join part52 (join part53 (join part54 (join part55 (join part56 (join part57 (join part58 (join part59 (join part60 (join part61 (join part62 (join part63 (join part64 (join part65 (join part66 (join part67 (join part68 (join part69 (join part70 (join part71 (join part72 (join part73 (join part74 (join part75 (join part76 (join part77 (join part78 (join part79 (join part80 (join part81 (join part82 (join part83 (join part84 (join part85 (join part86 (join part87 (join part88 (join part89 (join part90 (join part91 (join part92 (join part93 (join part94 (part95)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact (result (by decide)).2 n m h8 hn

end Separation
