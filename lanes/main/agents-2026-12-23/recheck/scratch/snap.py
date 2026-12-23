"""Copy the oleans of all project modules in graph.txt (not Mathlib, not the toolchain) to a folder of this check; the check then does not see later builds."""
import os,shutil,sys
O='/home/other/.cache/logic-unity-olean-mirror/agents/recheck-out'
n=0;b=0
for l in open('graph.txt'):
    m,f,_,_=[x.strip() for x in l.split(' | ')]
    if '/toolchains/' in f or '/.lake/packages/' in f: continue
    for e in ('olean','olean.server','olean.private'):
        g=f[:-5]+e
        if os.path.exists(g):
            d=O+'/'+m.replace('.','/')+'.'+e; os.makedirs(os.path.dirname(d),exist_ok=True)
            shutil.copyfile(g,d); n+=1; b+=os.path.getsize(d)
print(n,'files',b>>20,'MB')
