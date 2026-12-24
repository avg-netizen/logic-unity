import os,re,collections,json,subprocess
mods={}
for d,_,fs in os.walk('LogicUnity'):
    for f in fs:
        if f.endswith('.lean'):
            p=os.path.join(d,f); mods[p[:-5].replace('/','.')]=p
mods['LogicUnity']='LogicUnity.lean'
imp={m:[x for x in re.findall(r'^(?:public )?import (?:all )?(\S+)',open(p,errors='replace').read(20000),re.M)] for m,p in mods.items()}
rev=collections.Counter(x for v in imp.values() for x in set(v))
miss={m:[x for x in v if x.startswith('LogicUnity') and x not in mods] for m,v in imp.items()}; miss={k:v for k,v in miss.items() if v}
reach=set(); st=['LogicUnity']
while st:
    m=st.pop()
    if m in reach or m not in mods: continue
    reach.add(m); st+=imp[m]
noimp=[m for m in mods if rev[m]==0 and m!='LogicUnity']
out=[m for m in mods if m not in reach]
B='.lake/build/lib/lean/'
noole=[m for m in mods if not os.path.exists(B+m.replace('.','/')+'.olean')]
stale=[m for m in mods if m not in noole and os.path.getmtime(B+m.replace('.','/')+'.olean')<os.path.getmtime(mods[m])]
json.dump(dict(mods=mods,imp=imp,reach=sorted(reach),noimp=noimp,out=out,noole=noole,stale=stale),open('/tmp/claude-1002/s/862958720427/scratchpad/graph.json','w'))
print('modules',len(mods),'reachable from root',len(reach),'not reachable',len(out),'imported by none',len(noimp),'no olean',len(noole),'olean older than source',len(stale),'missing imports',miss)
def fam(m):
    s=m.split('.')[-1]; return re.match(r'(Road[A-Z][a-z]+|Dot[A-Z]?[A-Z]?[a-z]*|Gemini[A-Z][a-z]*|JointPins|Wilken2021|[A-Z][a-z]*|.*)',s)[1]
c=collections.Counter(fam(m) for m in out); print(c.most_common(40))
c=collections.Counter(fam(m) for m in noimp); print(c.most_common(40))
tr=set(subprocess.run(['git','ls-files','.'],capture_output=True,text=True).stdout.split('\n'))
print('untracked',[p for p in mods.values() if p not in tr]); print('no olean',noole[:40])
