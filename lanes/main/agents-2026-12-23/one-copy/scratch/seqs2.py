from seqs import *
sh=lambda P:'S '+wr(P[3:]).replace('/1','')
bad={l.split('\t')[0] for l in open('ranks.txt') if 'valid: no' in l}
L=[tuple(rd(t)) for t,b in RT.items() if b is not None and t.count('/')<=8]
L=[P for P in L if rule(list(P))==4 and P[:3]==tuple(S)]
full=0; F=[]; same=[]; const=0
H={k:collections.defaultdict(lambda:collections.defaultdict(list)) for k in (1,2,3,4,5)}
Q0={k:collections.defaultdict(lambda:collections.defaultdict(list)) for k in (1,2,3,4,5)}
for P in L:
    x=[rk(power(P,k)) for k in range(5)]; r=RT[wr(P)]
    if None in x[:3]: continue
    full+=1; F.append((P,x,r))
    if len(set(x))==1: const+=1
    for i in range(5):
        for j in range(i+1,4):
            if x[i] is not None and x[i]==x[j] and None not in (x[i+1],x[j+1]) and x[i+1]!=x[j+1]: same.append((P,x,r,i,j))
    for k in H:
        if None not in x[:k]: H[k][tuple(x[:k])][r].append(P)
        if None not in x[1:k+1]: Q0[k][tuple(x[1:k+1])][r].append(P)
print(len(L),'limit tapes,',full,'with ranks for 0, 1, 2 copies;',const,'constant; equal ranks with different next rank:',len(same))
for P,x,r,i,j in sorted(same,key=lambda s:(len(s[0]),s[0]))[:6]: print('  ',sh(P),x,r)
for nm,G in (('from 0 copies',H),('from 1 copy',Q0)):
    for k in G:
        b=[(min(len(P) for l in G[k][x].values() for P in l),x) for x in G[k] if len(G[k][x])>1]
        print(nm,k,'ranks:',len(G[k]),'lists,',sum(len(l)>1 for g in G[k].values() for l in [sum(g.values(),[])]),'with two tapes,',len(b),'fail')
        for _,x in sorted(b)[:3]:
            print('    ',x,{r:sh(min(l,key=lambda P:(len(P),P))) for r,l in G[k][x].items()})
