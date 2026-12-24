import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
mods=['CoitDisRank','CoitDisPart','CoitDisForm','CoitDisSet','CoitDisLev','CoitDisAe','CoitDisMain','CoitDisCtb','CoitDisFirst','PlainDis','PlainDisProof']
out=[];n=0
names=[]
for m in mods:
    out.append('import LogicUnity.CrossRepo.RoadCrossRootMain'+m)
    t=open(L+'RoadCrossRootMain'+m+'.lean').read()
    t=re.sub(r'/-.*?-/','',t,flags=re.S); t=re.sub(r'--.*','',t)
    st=[]
    for l in t.split('\n'):
        a=re.match(r'namespace (\S+)',l)
        if a: st.append(('n',a[1])); continue
        a=re.match(r'(noncomputable )?section( \S+)?$',l)
        if a: st.append(('s','')); continue
        if re.match(r'end( \S+)?$',l): st.pop(); continue
        a=re.match(r'(?:@\[.*?\] *)?(?:noncomputable |private |protected )*(abbrev|def|theorem|lemma|structure|inductive|instance) ([^\s:({\[]+)',l)
        if a:
            x=a[2]
            names.append(x[7:] if x.startswith('_root_.') else '.'.join([s[1] for s in st if s[0]=='n']+[x]))
open('AxL.lean','w').write('\n'.join(out+['#print axioms '+x for x in names])+'\n')
print(len(names))
