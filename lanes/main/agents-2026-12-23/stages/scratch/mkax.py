import re
M=['0','Three','2b','2c','Measure','Rank','Algebra','Notes']
o=['import LogicUnity.CrossRepo.RoadCrossRootMainStage']
for m in M:
    ns=f'LogicUnity.CrossRepo.MainStage{m}'
    for n in re.findall(r'^(?:theorem|noncomputable def) ([^\s:({\[]+)',open(f'MainStage{m}.lean').read(),re.M): o.append(f'#print axioms {ns}.{n}')
open('AxS.lean','w').write('\n'.join(o)+'\n'); print(len(o)-1)
