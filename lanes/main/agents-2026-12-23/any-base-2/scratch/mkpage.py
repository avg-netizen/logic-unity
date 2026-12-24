"""writes PageA.lean and PageB.lean: every theorem named on the page lanes/main/weak-base/EXPOSITION.md, with its statement and axioms"""
import re
t=open('/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/weak-base/EXPOSITION.md').read()
i=t.index('## 3. '); j=t.index('## 5. ')
def names(s):
    n=[]
    for x in re.findall(r"`([A-Za-z]+(?:\.[A-Za-z_]+)*[A-Za-z0-9_']*)`",s):
        if '_' in x and x not in n and x not in ('nat_main','nat_true','rca_main'): n.append(x)
    return n
for f,s,imp in (('PageA',t[:i],['KrsMain','UrdCode','RstMore','RcoCov','SocTree','SocKrs','BatSen','BatStd']),('PageB',t[i:j],['OccCmp','OccSen','SenClo','SenNam','NamStd','ReaSen','ClrSen','MifSen','DrvRca','HndSen','HndNam','HndPla','HndAca','OmcSen','OmcRec','OmcMin','OmcBel','RebLow','RebSen','RefDep','RefFix','RefSen','OmrAca','OmrIso','OmrRep','OmrSen','OmrStd','OmrSys'])):
    n=names(s)+(['Std.nat_true','Uni.ktX','Uni.ktlX','sig4','Std.nat_main'] if f=='PageA' else [])
    o=''.join(f'import LogicUnity.CrossRepo.RoadWeakBase{m}\n' for m in imp)+'/-! written by `mkpage.py`: the names on the page `lanes/main/weak-base/EXPOSITION.md` -/\nopen LogicUnity.CrossRepo\n'
    o+=''.join(f'#check @WeakBase.{x}\n#print axioms WeakBase.{x}\n' for x in dict.fromkeys(n)); open(f+'.lean','w').write(o); print(f,len(n))
