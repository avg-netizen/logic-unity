# copies the scratch files to modules with their final names
import re,sys,os
N={'FA':'RoadFreeExtLaws','FB':'RoadFreeExtCover','FC':'RoadFreeExtStart','FD':'RoadFreeExtMove','FE':'RoadFreeExtUniv','FF':'RoadFreeExtRefl','FG':'RoadFreeExtReal','FH':'RoadFreeExtTools','FI':'RoadFreeExtModel','FJ':'RoadFreeExtChain','FK':'RoadFreeExtClass','FL':'RoadFreeExtTop','FM':'RoadFreeExtMain'}
S=os.path.dirname(os.path.abspath(__file__)); T=sys.argv[1]
for k in sys.argv[2:]:
    s=open(f'{S}/{k}.lean').read()
    s=re.sub(r'^import (F[A-M])$',lambda m:'import LogicUnity.CrossRepo.'+N[m[1]],s,flags=re.M)
    open(f'{T}/{N[k]}.lean','w').write(s); print(N[k],s.count('\n'))
