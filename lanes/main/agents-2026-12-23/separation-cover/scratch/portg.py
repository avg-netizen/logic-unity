"""RoadWeakBaseSepG{Thy,Pi,Main} over the system M: RoadWeakBaseSepMG*."""
import re
from port_m import hide
P='LogicUnity.CrossRepo.'; G='../../separation-godel/scratch/'
for x in ['Thy','Pi','Main']:
    s=open(G+'RoadWeakBaseSepG%s.lean'%x).read()
    s=s.replace(P+'RoadWeakBaseSepDrv\n','RoadWeakBaseSepMDrv\n')
    for y in ['Thy','Pi','Main']: s=s.replace('import '+P+'RoadWeakBaseSepG%s\n'%y,'import RoadWeakBaseSepMG%s\n'%y)
    s=s.replace('import '+P+'RoadWeakBaseNextEpsSen\n','import '+P+'RoadWeakBaseCovOrdSen\n')
    s=s.replace('WeakBase.SepG','WeakBase.MSepG').replace('WeakBase.Sep ','WeakBase.MSep ').replace('WeakBase.Sep\n','WeakBase.MSep\n').replace('WeakBase.Sep.','WeakBase.MSep.')
    s=re.sub(r'(?<![\w.])Sep\.','MSep.',s)
    s=re.sub(r'\bNxE\.(%s)\b'%'|'.join(map(re.escape,hide)),r'NxE.Cvo.\1',s)
    s=re.sub(r'\b(tru_)?(next|nzer)(WOSent|Sent|_wo_iff)',lambda m:(m.group(1) or '')+'m'+m.group(2)+m.group(3),s)
    s=re.sub(r'/-!\n# (.*)\n','/-!\n# Over the system M in place of the canonical codes. \\1\n\nMade from `RoadWeakBaseSepG%s` by a change of names (lanes/main/agents-2026-12-23/separation-cover/scratch/portg.py); N, N₀ stand here for N(M), N₀(M).\n'%x,s,count=1)
    s=s.replace('WeakBase.NxE (N0)','WeakBase.NxE.Cvo (N0)')
    open('RoadWeakBaseSepMG%s.lean'%x,'w').write(s)
