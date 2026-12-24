import re,os
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
m={'ClaMul':'CoitClaMul','ClaOne':'CoitClaOne','PCla':'PlainCla','PClaProof':'PlainClaProof'}
for a,b in m.items():
    s=open(a+'.lean').read()
    s=re.sub(r'^import (ClaMul|ClaOne|PCla)$',lambda k:'import LogicUnity.CrossRepo.RoadCrossRootMain'+m[k.group(1)],s,flags=re.M)
    p=L+'RoadCrossRootMain'+b+'.lean'
    if os.path.exists(p) and open(p).read()!=s: print('update',b)
    open(p,'w').write(s)
