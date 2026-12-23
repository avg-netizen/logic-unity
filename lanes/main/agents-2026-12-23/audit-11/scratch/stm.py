import re,sys
# prints docstrings and statements without proofs
for f in sys.argv[1:]:
    s=open(f).read(); print('=====',f)
    for m in re.finditer(r'(?ms)^(/--.*?-/\s*)?((?:private |noncomputable )*(?:theorem|def|abbrev|structure|inductive|instance|example)\b.*?)(?=^\S|\Z)',s):
        d,b=m.group(1) or '',m.group(2)
        if re.match(r'(private |noncomputable )*theorem',b):
            i=b.find(':= '); j=b.find(':=\n'); k=[x for x in (i,j) if x>=0]
            # last ':=' at bracket depth 0
            depth=0;cut=len(b)
            for p,c in enumerate(b):
                if c in '([{⟨': depth+=1
                elif c in ')]}⟩': depth-=1
                elif depth==0 and b.startswith(':=',p): cut=p;break
                elif depth==0 and re.match(r'\n\s*\|',b[p:]): cut=p;break
            b=b[:cut]
        print(d.strip()); print(b.rstrip()[:1200]); print()
