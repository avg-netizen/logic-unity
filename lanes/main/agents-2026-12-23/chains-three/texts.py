"""Proposed texts (chains-three). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/'
LOGTEXT="""25 December 2026, chains-three (lane D): the proof of chains-two does not carry over to Core(R₃⁺) ≤ |Π¹₃-CA₀|. The step that fails is the last: for order 3 no sound rules generate initial segments, since the core has a gap (by hand from Lean), and soundness alone bounds only the generated part. Enough would be rules that are cofinal below each core point, which is row 33 with addition; not taken up. The reflection for ≤₃ is there, and no quantifier seems to be lost (outline). Note: lanes/main/agents-2026-12-23/chains-three/NOTE.md."""
T=[
('patterns-text/TEXT.md',"and this is ≤ κ₃. For n ≥ 3 we have no upper bound.",
 "and this is ≤ κ₃. For n ≥ 3 we have no upper bound. The proof for n = 2 uses that Carlson's rules generate initial segments of R₂⁺; for n = 3 no sound rules do that, since the core has a gap [hand, from Lean; N:chains-three]."),
('chains-two/NOTE.md',"- n ≥ 3 is not treated.",
 "- n ≥ 3: for n = 3 the last step fails, Fact 0 bounds only the generated part of the core (`../chains-three/NOTE.md`)."),
]
bad=0; B={}
for f,a,b in T:
    B.setdefault(f,open(R+f).read())
    n=B[f].count(a)
    if n!=1: bad+=1; print('NOT ONCE',n,f,a[:60])
    B[f]=B[f].replace(a,b)
    if '--show' in sys.argv: print(f,'\nOLD',a,'\nNEW',b,'\n')
if '--show' in sys.argv: print(LOGTEXT)
print('checked',len(T),'bad',bad)
if '--apply' in sys.argv and not bad:
    for f in B: open(R+f,'w').write(B[f])
