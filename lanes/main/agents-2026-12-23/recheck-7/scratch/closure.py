"""Number of modules under a module, read from the import lines of the sources (project, neighbours, Mathlib and its packages, toolchain)."""
import re,os,glob,sys
W='/home/other/storage/projects/palace2/projects/logic-unity/lean';I='/home/other/storage/projects/palace2/projects/inverse'
roots=[W]+glob.glob(W+'/.lake/packages/*')+[I+'/logic-lineages/lean',I+'/logic-lineages-papers/04-pure-r1-calculator/lean','/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/src/lean']
def src(m):
    for r in roots:
        f=r+'/'+m.replace('.','/')+'.lean'
        if os.path.exists(f): return f
for t in sys.argv[1:]:
    seen={t};st=[t];miss=set()
    while st:
        m=st.pop();f=src(m)
        if not f: miss.add(m);continue
        s=re.sub(r'/-.*?-/','',open(f).read(),flags=re.S);k=0
        L=[x for x in re.findall(r'^(?:public )?(?:meta )?import (?:all )?([\w.«»]+)',s,re.M)]
        if not re.search(r'^prelude',s,re.M): L.append('Init')
        for x in L:
            if x not in seen: seen.add(x);st.append(x)
    n=lambda p:sum(x.split('.')[0]==p for x in seen)
    print(t.split('.')[-1],len(seen),'modules: Mathlib',n('Mathlib'),', LogicUnity',n('LogicUnity'),', without source',len(miss),sorted(miss)[:5])
