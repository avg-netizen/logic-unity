"""Proposed texts (rules-gap). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/'
LOGTEXT="""25 December 2026, rules-gap (lane D): in Lean, for every order n ≥ 3, pure and with addition: no sound rules generate, for every least set, an initial segment of the ordinals that contains it (`RoadRulesGap.no_generation`); for n = 3 such segments contain no chains of L + 1 points, for one fixed L (`no_chain`). The reason is the gap in the core. Nothing on cofinality (row 33) or completeness (row 35). Note: lanes/main/agents-2026-12-23/rules-gap/NOTE.md."""
T=[
('patterns-text/TEXT.md',"for n = 3 no sound rules do that, since the core has a gap [hand, from Lean; N:chains-three].",
 "for n ≥ 3 no sound rules do that, since the core has a gap [Lean, `RoadRulesGap.no_generation`; N:rules-gap]. This does not exclude a bound by rules that reach only cofinally many points of the core."),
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
