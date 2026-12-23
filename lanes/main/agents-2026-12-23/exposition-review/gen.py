import random
from rank_from_text import *
random.seed(5)
def rt():
    P=list(B)
    for i in range(3,random.randint(3,8)+1):
        k=random.randint(1,min(i,6)); s=sorted(random.sample(range(i),k))
        t=tuple(s)+(i,i+1); n=len(t)
        l=(n-1)//2 if n%2 else (1 if n==4 else random.choice([n//2,n//2-1]))
        P.append((t,l))
    return P
def lp(P): return '['+','.join('(['+','.join(map(str,t))+'],%d)'%l for t,l in P)+']'
S=[];n5=0
seen=set()
while len(S)<400 or n5<80:
    P=rt()
    assert valid(P)
    if repr(P) in seen: continue
    seen.add(repr(P)); k=kind(P)
    if k==1: continue
    ins=k==5 and len(children(P,1))!=len(copy(P))
    if len(S)>=400 and not ins: continue
    if k==4: S.append((P,1,children(P,2)))
    else: S.append((P,0,children(P,1)))
    n5+= (k==5 and len(children(P,1))!=len(copy(P)))
    # also follow a few calls
    Q=children(P,1)
    for _ in range(3):
        if kind(Q)==1 or len(Q)>14: break
        S.append((Q,0,children(Q,1))); Q=children(Q,1)
print('import LogicUnity.CrossRepo.RawCallOrder\nopen LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawCallOrder')
print('-- %d with insertion at the first step'%n5)
import collections
print('-- rules used:',dict(collections.Counter(kind(a) for a,_,_ in S)))
parts=[S[i:i+50] for i in range(0,len(S),50)]
for i,p in enumerate(parts):
    print('def d%d : List (Pat × ℕ × Pat) := ['%i+',\n'.join('(%s,%d,%s)'%(lp(a),j,lp(b)) for a,j,b in p)+']')
print('#eval ('+' ++ '.join('d%d'%i for i in range(len(parts)))+').map (fun x => rawStep x.1 x.2.1 == some x.2.2) |>.foldl (fun (a,b) c => (a+1, if c then b+1 else b)) (0,0)')
