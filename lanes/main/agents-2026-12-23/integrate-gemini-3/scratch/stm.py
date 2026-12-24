# stm.py FILE...: the public statements of a file (up to := or by), without proofs
import re,sys
for f in sys.argv[1:]:
    s=open(f).read().split('\n'); i=0
    while i<len(s):
        if re.match(r'^(@\[.*\] )?(noncomputable )?(theorem|def|structure|abbrev|lemma|class|instance|inductive) ',s[i]):
            j=i; 
            while j<len(s) and not re.search(r':=( by)?\s*$|:= |where$',s[j]) and j-i<40: j+=1
            k=j+(12 if re.match(r'^(noncomputable )?(def|structure|abbrev|class|inductive)',s[i]) else 0)
            while k>j and not s[k-0].strip()=='' and False: k-=1
            b=[]
            for t in s[i:k+1]:
                if b and t.strip()=='': break
                b.append(t)
            print('%d: '%(i+1)+'\n'.join(b)); i=j+1
        else: i+=1
