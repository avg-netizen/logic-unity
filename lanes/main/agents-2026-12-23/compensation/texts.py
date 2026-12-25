"""Proposed texts (compensation, upper half). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/patterns-text/'
T=[
('TEXT.md',
 "Is its order type κ_{n+1}? We have no upper bound for it.",
 "Is its order type κ_{n+1}? For n = 2 we have an upper bound: Core(R₂⁺) ≤ |Π¹₃-CA₀| [hand, with Carlson 2009 and two theorems of Simpson's book as sources; no second reader; N:compensation]. With the outside theorem that is the type of the matrices with 4 rows, so it is ≤ κ₄; the conjecture asks for κ₃. For n ≥ 3 we have no upper bound."),
('TEXT.md',
 "If so, this claim, the conjecture for n = 2 and section 5 for N = 3 cannot all be right.",
 "If so, this claim, the conjecture for n = 2 and section 5 for N = 3 cannot all be right. The upper bound |Π¹₃-CA₀| for this core [hand; N:compensation] does not decide between them."),
]
bad=0; B={}
for f,a,b in T:
    B.setdefault(f,open(R+f).read())
    n=B[f].count(a)
    if n!=1: bad+=1; print('NOT ONCE',n,f,a[:60])
    B[f]=B[f].replace(a,b)
    if '--show' in sys.argv: print(f,'\nOLD',a,'\nNEW',b,'\n')
print('checked',len(T),'bad',bad)
if '--apply' in sys.argv and not bad:
    for f in B: open(R+f,'w').write(B[f])
