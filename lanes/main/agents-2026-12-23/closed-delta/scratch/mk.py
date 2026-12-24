import re,sys
B='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRootMainCoit'
def rd(n): return open(B+n+'.lean').read()
HEAD='''namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

'''
TAIL='\nend LogicUnity.CrossRepo.MainCoitPart.Dir.Cld\n'
def fix(s): return s.replace('LimC','Omc').replace('h1.1.limit','h1.limit')
