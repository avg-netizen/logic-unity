import re,sys
B='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRootMainCoit'
def rd(n): return open(B+n+'.lean').read()
HEAD='''namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

'''
TAIL='\nend LogicUnity.CrossRepo.MainCoitPart.Dir.Ale\n'
def rep(s,a,b,n=1):
    c=s.count(a)
    if c==0 or (n and c!=n): raise SystemExit(f'count {c}: {a[:80]!r}')
    return s.replace(a,b)
