# theorems with the same statement text (without the name) in two modules; and files with the same content. Text only: the context of variables is not compared
import os,re,collections,hashlib
S=collections.defaultdict(list);H=collections.defaultdict(list);n=0
for d,_,fs in os.walk('lean/LogicUnity'):
    for f in fs:
        if not f.endswith('.lean'): continue
        t=open(os.path.join(d,f),errors='replace').read(); H[hashlib.sha1(t.encode()).hexdigest()].append(f)
        t=re.sub(r'/-.*?-/','',t,flags=re.S); t=re.sub(r'--.*','',t)
        for m in re.finditer(r'(?:theorem|lemma)\s+([^\s:({\[]+)(.*?):=',t,re.S):
            s=re.sub(r'\s+',' ',m[2]).strip(); n+=1
            if len(s)>=60: S[s].append((f[:-5],m[1]))
print('theorems',n,'identical files',[v for v in H.values() if len(v)>1][:20])
D={s:v for s,v in S.items() if len({a for a,_ in v})>1}
print('statements in more than one module',len(D),'copies too many',sum(len(v)-1 for v in D.values()))
fam=lambda m:re.match(r'(RoadCrossRootMain|RoadCrossRoot|RoadWeakBase|RoadMixed|Road|Dot|Gemini|JointPins|Wilken|Image|Realize|B(?=[A-Z])|Rn|[A-Z][a-z]*|.*)',m)[1]
c=collections.Counter(tuple(sorted({fam(a) for a,_ in v})) for v in D.values()); print(c.most_common(30))
pair=collections.Counter()
for v in D.values():
    ms=sorted({a for a,_ in v})
    for i in range(len(ms)):
        for j in range(i): pair[(ms[j],ms[i])]+=1
print('pairs'); [print(' ',k,v) for k,v in pair.most_common(45)]
print('ours'); 
for s,v in D.items():
    if any(a.startswith(('RoadWeakBase','RoadMixed','RoadCrossRootMain')) for a,_ in v): print('  ',v[:4],s[:140])
