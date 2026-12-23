"""stmts.py Module...: header, docstrings, definitions in full, theorems without proofs."""
import sys,re
D='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRoot'
kw=re.compile(r'^(@\[[^\]]*\] *)?(private |protected |noncomputable |scoped )*(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque|partial def)\b')
for n in sys.argv[1:]:
    print('#'*8,n)
    L=open(D+n+'.lean').read().split('\n'); i=0
    # blocks: split at blank line or at decl start in col 0
    out=[];mode=None;com=False
    for l in L:
        if com:
            out.append(l)
            if '-/' in l: com=False
            continue
        if l.startswith('/-'):
            out.append(l); com='-/' not in l; mode=None; continue
        m=kw.match(l)
        if m:
            mode='t' if m.group(3) in('theorem','lemma') else 'd'
        elif l and not l.startswith(' ') and not l.startswith('|'):
            mode='o'
        if mode=='t':
            k=re.search(r':=( by\b.*| *$| .*)$',l)
            # binder defaults (x:=y) have no space before
            k=re.search(r' :=( |$)',l)
            if k: out.append(l[:k.start()]); mode='skip'
            elif re.match(r'^  \| .*=>',l): mode='skip'
            else: out.append(l)
        elif mode=='d': out.append(l)
        elif mode=='o' and not re.match(r'^(import|#print|end|open)',l): out.append(l)
    print('\n'.join(x for x in out if x.strip()))
