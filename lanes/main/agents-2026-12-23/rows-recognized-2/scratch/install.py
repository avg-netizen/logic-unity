# install.py Module…: strip the #print lines, set the final imports, write new modules (refuses to overwrite)
import sys,re,os
R='/home/other/storage/projects/palace2/projects/logic-unity/'
for m in sys.argv[1:]:
    s=open(R+'lanes/main/agents-2026-12-23/rows-recognized-2/scratch/'+m+'.lean').read()
    s='\n'.join(l for l in s.split('\n') if not l.startswith('#print axioms'))
    s=re.sub(r'^import RoadMixedRecog',r'import LogicUnity.CrossRepo.RoadMixedRecog',s,flags=re.M)
    assert 'sorry' not in s
    p=R+'lean/LogicUnity/CrossRepo/'+m+'.lean'
    assert not os.path.exists(p),p
    open(p,'w').write(s); print(p)
