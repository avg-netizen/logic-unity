# pairs.py: tapes V, V' with ranks equal and the same block D after them with different ranks
from table import *
import collections
def valid_all():
    bad={l.split('\t')[0] for l in open('ranks.txt') if 'valid: no' in l}
    return [P for P in dict.fromkeys(X5()+X6()+X7()) if (norm(P,1500,120) or ('',0))[0] not in bad]
if __name__=='__main__':
    U=valid_all(); G=collections.defaultdict(lambda: collections.defaultdict(list)); n=0
    for P in U:
        r=rk(P)
        if r is None: continue
        n+=1
        for k in (1,2,3):
            if len(P)-k>=3:
                V=P[:-k]; v=rk(V)
                if v is not None: G[k,key(P,k)][v].append((r,V))
    print(len(U),'tapes,',n,'with a rank')
    for k in (1,2,3):
        D=[d for d in G if d[0]==k]; two=0; badD=0; ex=[]
        for d in D:
            for v,l in G[d].items():
                rs={r for r,_ in l}
                two+=len(l)>1
                if len(rs)>1:
                    badD+=1
                    for a in l:
                        for b in l:
                            if a[0]<b[0]: ex.append((len(a[1])+len(b[1]),sum(len(x[0]) for x in a[1]+b[1]),v,a,b,d))
        ex.sort(key=lambda e:e[:3])
        print('D with',k,'rows:',len(D),'; pairs (D, rank of V) with at least two V:',two,'; of these with different ranks of V D:',badD)
        for e in ex[:8]: print('   rank V =',e[2],'| V',wr(e[3][1])[35:],'| V\'',wr(e[4][1])[35:],'| D',e[5][1],'|',e[3][0],'|',e[4][0])
