"""F's modules RoadWeakBaseSep{Drv,Sum,Tre,Fal,Red} over the system M: RoadWeakBaseSepM*."""
import re
from port_m import hide
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
P='LogicUnity.CrossRepo.'
for x in ['Drv','Sum','Tre','Fal','Red']:
    s=open(L+'RoadWeakBaseSep%s.lean'%x).read()
    for y in ['Ord','Drv','Sum','Tre','Fal','Red']: s=re.sub(r'^import LogicUnity\.CrossRepo\.RoadWeakBaseSep%s$'%y,'import RoadWeakBaseSepM%s'%y,s,flags=re.M)
    s=s.replace('import '+P+'RoadWeakBaseNextEpsNot','import '+P+'RoadWeakBaseCovOrdNot')
    s=s.replace('WeakBase.Sep\n','WeakBase.MSep\n').replace('WeakBase.Sep.','WeakBase.MSep.')
    s=re.sub(r'(?<![\w.])Sep\.','MSep.',s)
    s=re.sub(r'\bNxE\.(%s)\b'%'|'.join(map(re.escape,hide)),r'NxE.Cvo.\1',s)
    s=s.replace('open LogicUnity.CrossRepo.WeakBase.NxE hiding sm\n','open LogicUnity.CrossRepo.WeakBase.NxE hiding sm '+' '.join(hide)+'\nopen LogicUnity.CrossRepo.WeakBase.NxE.Cvo\n')
    def f(m):
        n=m.group(1).split(); a=[i for i in n if i not in hide]; b=[i for i in n if i in hide]
        return 'open LogicUnity.CrossRepo.WeakBase.NxE (%s)\nopen LogicUnity.CrossRepo.WeakBase.NxE.Cvo (%s)\n'%(' '.join(a),' '.join(b))
    s=re.sub(r'open LogicUnity\.CrossRepo\.WeakBase\.NxE \(([^)]*)\)\n',f,s)
    s=re.sub(r'/-!\n# (.*)\n','/-!\n# Over the system M in place of the canonical codes. \\1\n\nMade from `RoadWeakBaseSep%s` by a change of names (lanes/main/agents-2026-12-23/separation-cover/scratch/portm.py); N, N₀ stand here for N(M), N₀(M).\n'%x,s,count=1)
    s=re.sub(r'^universe u\n+','',s,flags=re.M).replace('Model.{u}','Model.{0}').replace('.{u}','.{0}').replace('Type u','Type')
    open('RoadWeakBaseSepM%s.lean'%x,'w').write(s)
