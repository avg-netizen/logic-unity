"""sigs.py files: headers, definitions in full, statements of theorems without their proofs."""
import re,sys
for f in sys.argv[1:]:
    t=open(f).read(); print('#####',f.split('/')[-1])
    out=[]; mode=0
    for b in re.split(r'\n(?=(?:/--|/-!|@\[|private |protected |noncomputable |theorem |lemma |def |abbrev |structure |inductive |instance |variable|namespace|section|end |open |#print|local ))',t):
        s=re.sub(r'/-.*?-/','',b,flags=re.S).strip()
        if re.match(r'(open|namespace|end|#print|section|import)',s): continue
        m=re.search(r'\b(theorem|lemma)\b',s[:60]) 
        if m:
            d=0;k=None
            for i in range(len(b)-1):
                c=b[i]
                if c in '([{⟨': d+=1
                elif c in ')]}⟩': d-=1
                elif d==0 and b[i:i+2]==':=' and not re.search(r'\b(let|have)\s+[^\n;:]*(:[^\n;=]*)?$',b[:i].split('\n')[-1].split(';')[-1]): k=i;break
            b=b[:k]
        out.append(b.strip())
    print('\n'.join(o for o in out if o))
