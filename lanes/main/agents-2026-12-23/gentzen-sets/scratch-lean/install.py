# install.py Module…: strip the #print lines, set the final imports, write the modules; may overwrite only this task's own modules (prefix RoadWeakBaseGtz)
import sys,re,os
R='/home/other/storage/projects/palace2/projects/logic-unity/'
for m in sys.argv[1:]:
    s=open(R+'lanes/main/agents-2026-12-23/gentzen-sets/scratch-lean/'+m+'.lean').read()
    s='\n'.join(l for l in s.split('\n') if not l.startswith('#print axioms'))
    s=re.sub(r'^import Road',r'import LogicUnity.CrossRepo.Road',s,flags=re.M)
    assert 'sorry' not in s
    p=R+'lean/LogicUnity/CrossRepo/'+m+'.lean'
    assert m.startswith('RoadWeakBaseGts'),m
    open(p,'w').write(s); print(p)
