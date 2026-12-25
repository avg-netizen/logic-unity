"""clash-dot.py <files...>: full names defined in the given files that are also defined in another module of lean/ (text scan, from kt-order/scratch/clash.py)."""
import re,glob,sys,collections
W=collections.defaultdict(list)
D=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+(?:inductive\s+)?([^\s:({\[⦃]+)')
def scan(f):
    st=[]; com=0
    for i,l in enumerate(open(f,errors='replace'),1):
        if com or l.lstrip().startswith('/-'):
            com+=l.count('/-')-l.count('-/'); com=max(com,0)
            if not l.lstrip().startswith('/--') or '-/' not in l or not l.split('-/',1)[1].strip(): continue
            l=l.split('-/',1)[1]
        m=re.match(r'^\s*(?:noncomputable\s+)?(namespace|section|mutual)\b\s*(\S*)',l)
        if m: st.append((m[1],m[2])); continue
        if re.match(r'^\s*end\b',l):
            if st: st.pop()
            continue
        if re.match(r'^\s*private\b',l): continue
        m=D.match(l)
        if m:
            n=m[2]; p=[b for a,b in st if a=='namespace' and b]
            W[n[7:] if n.startswith('_root_.') else '.'.join(p+[n])].append((f.split('/')[-1],i))
own=[a.split('/')[-1] for a in sys.argv[1:]]
R='/home/other/storage/projects/palace2/projects/logic-unity/lean/'
for f in glob.glob(R+'**/*.lean',recursive=True):
    if '/.lake/' in f or f.split('/')[-1] in own: continue
    scan(f)
for a in sys.argv[1:]: scan(a)
o=[n for n,v in W.items() if any(f in own for f,_ in v)]
print(len(o),'names in',len(own),'files;',len(W),'in all')
for n in o:
    if len({f for f,_ in W[n]})>1: print('CLASH',n,W[n])
