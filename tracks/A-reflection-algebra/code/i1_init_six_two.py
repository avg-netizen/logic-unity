import sys, collections, random
sys.path.insert(0,'.')
from blp import *
Z=((0,1,2),(0,1,2,3))
rows=[((0,1,2,3,4),2),((0,1,2,3,4,5),2),((0,1,2,3,5,6),3),((0,1,2,3,5,6,7),3),((3,5,6,7,8),2),((3,5,6,7,8,9),2)]
P=(Z+tuple(r for r,_ in rows),(1,1)+tuple(l for _,l in rows))
assert is_blp(P), 'initChild not valid as typed'
rng=random.Random(3)
six=collections.Counter(); acts=collections.Counter(); seen=0; comp=collections.Counter()
def norm(s,n):  # entries relative: base names kept, others as offset from own index n
    return tuple(x if x<3 else ('n-%d'%(n-x)) for x in s)
for trial in range(int(sys.argv[1])):
    p=P
    for step in range(int(sys.argv[2])):
        c=case(p)
        if c=='zero': break
        s,l=p[0][-1],p[1][-1]; n=length(p)
        if len(s)==6 and l==2:
            seen+=1
            lo,hi=s[-4],s[-3]
            cp=copied(p)
            kind='blocked' if cp is None else 'copies %d rows'%(hi-lo)
            completes = (cp is not None and M(p)!=cp)
            six[(s[0] if s[0]<3 else 'head>=3', s[1] if s[1]<3 else '>=3', kind, 'completion' if completes else 'plain')]+=1
        if c=='limit': p=E(p,rng.choice([1,1,2]))
        elif c=='M': p=M(p)
        else: p=delete(p)
        if length(p)>400: break
print('terminal (6,2) rows seen',seen)
for k,v in six.most_common(20): print(v,k)
