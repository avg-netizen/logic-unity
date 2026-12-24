exec(open('/home/other/.cache/logic-unity-scratch/clean-up/deps.py').read())
suf=set(); 
for l in open('/home/other/.cache/logic-unity-scratch/clean-up/names.txt'):
    n=l.rsplit(' ',1)[0]; p=n.split('.')
    for i in range(len(p)): suf.add('.'.join(p[i:]))
    # middle parts (namespaces)
    for i in range(1,len(p)): suf.add('.'.join(p[max(0,i-3):i])); suf.add(p[i-1]); suf.add('.'.join(p[max(0,i-2):i]))
print(len(suf),flush=True)
mods=set(x.split('.')[-1] for x in imp)|set(m.split('.')[-1] for m in rev)
out=[]
for x in sorted(own):
    t=src(x)
    com=re.findall(r'/-.*?-/|--[^\n]*',t,re.S)
    code=re.sub(r'/-.*?-/|--[^\n]*','',t,flags=re.S)
    words=set(re.findall(r"[\w'!?₀-₉]+",code))
    for c in com:
        for q in re.findall(r'`([^`\n]+)`',c):
            q0=q.strip()
            if not re.fullmatch(r"[^\W\d][\w'!?]*(\.[\w'!?]+)*",q0): continue
            if q0 in suf or q0 in words or q0.split('.')[-1] in mods or q0 in mods: continue
            out.append((x.split('.')[-1],q0))
import itertools
print(len(out)); 
for m,g in itertools.groupby(out,key=lambda z:z[0]): print(m,sorted(set(q for _,q in g)))
