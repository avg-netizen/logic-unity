"""clash.py file...: full names defined in the given files that are also defined in a module of lean/ or in another given file (text scan, as kt-order/scratch/clash.py; private names left out)."""
import re,glob,sys,collections
D=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+(?:inductive\s+)?([^\s:({\[⦃]+)')
W=collections.defaultdict(list)
def scan(f):
    st=[];com=0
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
given=sys.argv[1:]; g={f.split('/')[-1] for f in given}
for f in given: scan(f)
own=set(W)
for f in glob.glob('lean/**/*.lean',recursive=True):
    if '/.lake/' in f or f.split('/')[-1] in g: continue
    scan(f)
print(len(own),'names in',len(given),'files;',len(W),'in all')
for n in sorted(own):
    if len({f for f,_ in W[n]})>1: print('CLASH',n,W[n])
