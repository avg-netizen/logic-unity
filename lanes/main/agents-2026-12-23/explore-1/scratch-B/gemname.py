# gemname.py: theorems of ours named in backquotes in the documents: which rest on a Gemini module, and on which (full closure, not one path)
import json,re,glob,collections,os,sys
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity')
O='/home/other/.cache/logic-unity-scratch/explore-1-B/'; j=json.load(open('/tmp/claude-1002/s/862958720427/scratchpad/gem.json')); G=set(j['prod'])
name={};mod={};kind={};E={};cur=None;byn=collections.defaultdict(list)
for l in open(O+'edges.txt'):
    if l[0]=='M': cur=l.split()[1].split('.')[-1]
    elif l[0]=='C': _,k,kd,n=l.rstrip('\n').split(' ',3); k=int(k); name[k]=n;mod[k]=cur;kind[k]=kd;byn[n].append(k)
    elif l[0]=='E': p=l.split(); E[int(p[1])]=[int(x) for x in p[2:]]
last=collections.defaultdict(list)
for k,n in name.items():
    if mod[k].startswith('Road') and kind[k] in('thm','def'): last[n.split('.')[-1]].append(k)
def clos(k):
    seen={k};st=[k]
    while st:
        u=st.pop()
        for v in E.get(u,[]):
            if len(byn[name[v]])>1 and any(mod[x]==mod[u] for x in byn[name[v]]) and mod[v]!=mod[u]: continue
            if v not in seen: seen.add(v);st.append(v)
    return {mod[v] for v in seen if mod[v] in G}
memo={}
docs=['ROADMAP.md','ROADMAP-DETAILS.md']+sorted(glob.glob('lanes/main/*/EXPOSITION.md'))
allc=collections.Counter()
for f in docs:
    t=open(f).read(); ns={x.split('.')[-1] for x in re.findall(r'`([\w.\']+)`',t)}
    y=n_=0;amb=0;c=collections.Counter();free=[]
    for x in ns:
        ks=last.get(x,[])
        ks=[k for k in ks if kind[k]=='thm']
        if not ks: continue
        if len(ks)>1: amb+=1; continue
        k=ks[0]; memo[k]=memo.get(k) if k in memo else clos(k)
        if memo[k]: y+=1; c.update(memo[k])
        else: n_+=1
    print(f,'theorems of ours named once in Lean:',y+n_,'; rest on Gemini:',y,'; ambiguous names left out:',amb); print('    ',c.most_common(12))
print('\nMAIN RESULTS')
for x in sys.argv[1:]:
    for k in last.get(x,[]): print('  ',x,mod[k],sorted(clos(k)) or 'nothing by Gemini')
print('\nSTATEMENTS (closure of the definition that is the statement) and the constants by Gemini used')
def consts(k):
    seen={k};st=[k]
    while st:
        u=st.pop()
        for v in E.get(u,[]):
            if len(byn[name[v]])>1 and any(mod[x]==mod[u] for x in byn[name[v]]) and mod[v]!=mod[u]: continue
            if v not in seen: seen.add(v)
            if v in seen and mod[v] not in G and v not in done.setdefault(k,set()): done[k].add(v); st.append(v)
    return sorted({mod[v]+'.'+name[v].split('.')[-1] for v in seen if mod[v] in G})
done={}
for x in ['MainQuestion','MainResults','MoreResults','ArithResults','RootResults','RunResults','JointResults','CountResults','BaseResults']:
    for k in byn and [k for k,n in name.items() if n.split('.')[-1]==x and mod[k].startswith('RoadCrossRootPlain') and kind[k]=='def']: print('  ',x,mod[k],consts(k)[:6] or 'nothing by Gemini')
for x in ['clos_rep','benchmark','rf_core','mainResults','ffmArSent_nat','wo_of_tree_wqo_free']:
    for k in last.get(x,[]): r=consts(k); print('  ',x,mod[k],len(r),r[:7])
import collections as C
fam=lambda s:next((n for n,p in [('RCA0','RoadWeakBase'),('Mixed','RoadMixed'),('Track A','RoadCrossRootMainTrack'),('one measure','RoadCrossRootMain(?:Coit|Meas|Bench|Plain)'),('CROSS-ROOT','RoadCrossRoot'),('finite proof','RoadFinite')] if re.match(p,s)),'other')
rev=C.defaultdict(list)
for k,us in E.items():
    for v in us:
        if len(byn[name[v]])>1 and any(mod[x]==mod[k] for x in byn[name[v]]) and mod[v]!=mod[k]: continue
        rev[v].append(k)
for lab,H in [('any Gemini module',G),('the four GeminiFiniteProof*',{g for g in G if g.startswith('Gemini')})]:
    s={k for k in name if mod[k] in H}; st=list(s)
    while st:
        for k in rev[st.pop()]:
            if k not in s: s.add(k); st.append(k)
    a=C.Counter(fam(mod[k]) for k in name if mod[k].startswith('Road') and kind[k]=='thm'); b=C.Counter(fam(mod[k]) for k in s if mod[k].startswith('Road') and kind[k]=='thm')
    print(lab,{f:(b[f],a[f]) for f in a}); 
    if lab[0]=='t': print('    RCA0/Mixed modules:',sorted({mod[k] for k in s if fam(mod[k]) in('RCA0','Mixed') and kind[k]=='thm'}))
