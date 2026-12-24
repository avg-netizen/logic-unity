# hard.py: the tapes of n45.txt whose run does not come to width 5 at once: reached from P = D_1 (which has a rank), D_2, D_3 ? do they reach P, F ?
from rules import *
from fam import D
from over import rc
F=S+parse('2,3,4,5/1 0,1,2,4,5,6/3')
H=[]
for l in open('n45.txt'):
    f=l.split('|')
    if 'budget' in f[0] or 'limit' in f[3] or 'budget' in f[3]: H.append(f[1].strip())
if __name__=='__main__':
    print(len(H))
    q=open('hard.batch','w')
    for h in H:
        X=B+parse(h); q.write(''.join('('+','.join(map(str,r))+')/%d'%l for r,l in X)+' --limit 120\n')
        print(h,'| from D1..D3:',[rc(D(k),X,3000) for k in (1,2,3)],'| reaches F, P, D2:',[rc(X,Z,1500) for Z in (F,D(1),D(2))],flush=True)
