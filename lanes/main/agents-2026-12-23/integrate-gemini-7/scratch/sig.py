"""sig.py FILE [regex]: signatures (up to ':= by' / ':=' at depth 0) of theorems, full text of defs/structures/inductives."""
import re,sys
t=open(sys.argv[1]).read().split('\n'); rx=re.compile(sys.argv[2]) if len(sys.argv)>2 else None
K=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped|partial)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque)\b\s*(\S*)')
S=re.compile(r'^(?:@\[|/--|/-!|private|protected|noncomputable|theorem|lemma|def|abbrev|structure|inductive|class|instance|end\b|namespace|section|variable|open|set_option|#|omit)')
i=0
while i<len(t):
    m=K.match(t[i])
    if not m:
        if re.match(r'^(variable|open|namespace|section|local notation|notation)',t[i]): print(t[i])
        i+=1; continue
    j=i+1
    while j<len(t) and not S.match(t[j]): j+=1
    b='\n'.join(t[i:j]).rstrip()
    if m[1] in('theorem','lemma') or (m[1]=='instance'):
        d=0
        for k,c in enumerate(b):
            if c in '([{⟨⦃': d+=1
            elif c in ')]}⟩⦄': d-=1
            elif d==0 and b.startswith(':=',k): b=b[:k].rstrip(); break
    if (not rx) or rx.search(m[2]): print(f'{i+1}: {b}')
    i=j
