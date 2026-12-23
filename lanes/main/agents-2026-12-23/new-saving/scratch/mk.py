# mk.py: base tape of e_1's last digit row plus rows given by parent slots; a final row can be given in full
import sys
A='(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,3,4,5)/3(3,4,5,6)(0,1,2,5,6,7)/3(3,4,7,8)(0,1,2,7,8,9)/3'
for l in sys.stdin:
    w=l.split(); n=9; o=A
    if not w: continue
    for x in w:
        if x[0]=='[':
            r=[int(y) for y in x[1:-1].split(',')]; o+='('+','.join(map(str,r))+')'+('/%d'%(len(r)//2) if len(r)>4 and len(r)%2==0 else '')
        else: o+='(0,1,2,%d,%d,%d)/3'%(int(x),n,n+1)
        n+=1
    print(o)
