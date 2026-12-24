"""part.py: is the place where a sub-term is written a chart of the tape of that sub-term? For the points 0,1,2 and the block, every row of the sub-term's tape is derived. Places only."""
from link import T,STEM
from der import closure,holds
import sys
s='s';one=('m',s,s,(),());k1=('m',s,s,(s,),(0,1));r1=('r',one)
RD=int(sys.argv[1]) if len(sys.argv)>1 else 2
def test(name,q,sub,rd=2):
    U=T(q);Q=T(sub);n=len(Q);S=closure(U,rd,60000);out=[]
    for i,(r,l) in enumerate(U):
        if len(r)==6 and r[0]==0 and i+n-3<=len(U):
            a,b=r[3],r[4]
            if (a,b)==(3,4): continue
            m={0:0,1:1,2:2,3:a};m.update({4+k:b+k for k in range(n-2)})
            bad=[j+1 for j,(t,u) in enumerate(Q) if not holds(S,tuple(m[x] for x in t),u)]
            lit=sum((tuple(m[x] for x in t),u)==U[i+j-3] for j,(t,u) in enumerate(Q) if j>=3)
            if len(bad)<=3: out.append((a,b,'rows not derived',bad,'rows literally there',lit,'of',n-3))
    print(name,len(U),'pieces',len(S),out,flush=True)
test('move s (move s s)',('m',s,one,(),()),one,RD)
test('move (move s s) s',('m',one,s,(),()),one,RD)
test('kid move s s',('m',s,s,(one,),(0,)),one,RD)
test('kid move s s (s) 01',('m',s,s,(k1,),(0,)),k1,RD)
test('raise inside: move s (raise(move s s))',('m',s,r1,(),()),r1,RD)
test('raise outside: raise(move s (move s s)), sub-term raise(move s s)',('r',('m',s,one,(),())),r1,RD)
