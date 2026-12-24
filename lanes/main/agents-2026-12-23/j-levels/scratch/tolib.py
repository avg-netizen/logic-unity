import re,os
S=os.path.dirname(os.path.abspath(__file__)); L=S.split('/lanes/')[0]+'/lean/LogicUnity/CrossRepo/'
N=['J','JTerm','JCert','JRec','JForm','JLev','JThm','JMeas','JJump']
for n in N:
    s=open(f'{S}/{n}.lean').read()
    s=re.sub(r'^import (J\w*)$',lambda m:'import LogicUnity.CrossRepo.RoadCrossRootMainPlain'+m[1],s,flags=re.M)
    open(f'{L}RoadCrossRootMainPlain{n}.lean','w').write(s)
