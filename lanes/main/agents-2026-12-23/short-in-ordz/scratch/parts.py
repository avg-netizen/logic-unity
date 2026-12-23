#!/usr/bin/env python3
# parts.py OUT IN...: the different last parts (from the last row (0,1,2,c+1,c+2) on, moved down to base) of the settled tapes in the files, short ones first,
# each with the number of settled tapes, one of them and one source
import re,sys
sys.dont_write_bytecode=True
D={}
for f in sys.argv[2:]:
    for l in open(f):
        q,c,s=l.split()
        R=[([int(x) for x in m[1].split(',')],m[2] or '') for m in re.finditer(r'\(([\d,]+)\)(/\d+)?',q)]
        c=max(i for i in range(2,len(R)) if R[i][0]==[0,1,2,i+1,i+2])
        k='(0,1,2)(0,1,2,3)'+''.join('('+','.join(str(x if x<3 else x-(c-2)) for x in r)+')'+p for r,p in R[c:])
        e=D.setdefault(k,[0,q,s]); e[0]+=1
        if len(re.findall(r'\(',s))<len(re.findall(r'\(',e[2])) or len(q)<len(e[1]): e[1],e[2]=q,s
with open(sys.argv[1],'w') as o:
    for k in sorted(D,key=lambda k:(k.count('('),k)): print(k,*D[k],file=o)
print(len(D),'different last parts')
