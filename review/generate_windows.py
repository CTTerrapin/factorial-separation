"""Write contiguous square checks. The only numeric data are range endpoints."""
from pathlib import Path
out = Path("SquareWindows")
out.mkdir(exist_ok=True)
allmodules=[]
for q in range(96):
    a, b = max(8, 512*q), 512*(q+1)
    lines=['module','','public import SquareCheck','','@[expose] public section','namespace Separation.SquareCheck','set_option maxRecDepth 16384','set_option maxHeartbeats 6000000','']
    for j in range(4):
        i=max(8,512*q+j*128)
        end=512*q+(j+1)*128
        lines.extend([f'theorem w{i} : Window {i} {end} (factLit% {i}) (factLit% {end}) :=',
            f'  certify {i} {end-i} (factLit% {i}) (factLit% {end}) (by decide +kernel) (by decide +kernel)',''])
    expr = f'w{b-128}'
    for j in reversed(range(3)):
        expr = f'join w{max(8,512*q+j*128)} ({expr})'
    lines.extend([f'theorem part{q} : Window {a} {b} (factLit% {a}) (factLit% {b}) :=', f'  {expr}','','end Separation.SquareCheck',''])
    (out/f'B{q:02}.lean').write_text('\n'.join(lines))
    allmodules.append(f'public import SquareWindows.B{q:02}')
expr = 'part95'
for j in reversed(range(95)):expr=f'join part{j} ({expr})'
Path('SquareSmall.lean').write_text('module\n\n'+'\n'.join(allmodules)+'''

@[expose] public section
namespace Separation
open SquareCheck

theorem square_small (n m : ℕ) (h8 : 8 ≤ n) (hn : n < 49152) :
    m^2 + n*n < n.factorial ∨ n.factorial + n*n < m^2 := by
  have result : Window 8 49152 (factLit% 8) (factLit% 49152) :=
    '''+expr+'''
  exact (result (by decide)).2 n m h8 hn

end Separation
''')
