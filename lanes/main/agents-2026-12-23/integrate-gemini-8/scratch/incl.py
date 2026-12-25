"""incl.py: for the new GeminiRecover files, which theorem/def statements (normalized text up to :=, namespace names removed) occur in another new file."""
import re,glob,os,collections
I='/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/'
OLD={'MultiPoints','TwoPoints','StageSix'}
D=re.compile(r'^(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable )*)(theorem|lemma|def|abbrev|inductive|structure)\s+(\S+)',re.M)
F={}
for f in sorted(glob.glob(I+'GeminiRecover*.lean')):
    n=os.path.basename(f)[13:-5]
    if n in OLD: continue
    t=re.sub(r'/-.*?-/','',open(f).read(),flags=re.S); t=re.sub(r'--.*','',t)
    ms=list(D.finditer(t)); d={}
    for i,m in enumerate(ms):
        end=ms[i+1].start() if i+1<len(ms) else len(t)
        b=t[m.start(3):end]
        s=b if m[2] in('def','abbrev','inductive','structure') else b.split(':=')[0]
        s=re.split(r'\n(?:end|namespace|section|variable|open|#print|set_option|local|instance)\b',s)[0]
        s=re.sub(r'\s+','',s.replace('GeminiRecover'+n,'NS'))
        d[m[3]]=(s,'private' in m[1],m[2])
    F[n]=d
    pr=re.findall(r'#print axioms (\S+)',t); F[n+'#']=pr
N=[n for n in F if '#' not in n]
for n in N:
    d=F[n]; c=collections.Counter()
    for o in N:
        if o!=n:
            k=sum(1 for x,(s,_,_) in d.items() if x in F[o] and F[o][x][0]==s)
            if k: c[o]=k
    print(f'== {n}: {len(d)} declarations; same in:',dict(c.most_common(6)))
    for p in F[n+'#']:
        q=p.split('.')[-1]
        w=[o for o in N if o!=n and q in F[o] and q in d and F[o][q][0]==d[q][0]]
        w2=[o for o in N if o!=n and q in F[o] and o not in w]
        print('   ',p.split('.')[-1],'| same:',','.join(w),'| name only:',','.join(w2))
