"""clash.py [name...]: full names defined in RoadWeakBaseLadUse*.lean that are also defined in another module of lean/ (text scan with namespaces and sections; private names left out). Extra arguments: names to look up."""
import re,glob,sys,collections
W=collections.defaultdict(list)
D=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+(?:inductive\s+)?([^\s:({\[⦃]+)')
for f in glob.glob('lean/**/*.lean',recursive=True):
    if '/.lake/' in f: continue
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
own=[n for n,v in W.items() if any(f.startswith('RoadWeakBaseLadUse') for f,_ in v)]
print(len(own),'names in LadUse*;',len(W),'in all')
for n in own:
    if len({f for f,_ in W[n]})>1: print('CLASH',n,W[n])
for a in sys.argv[1:]: print(a,W.get(a,'free'))
