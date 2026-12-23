# shape.py: verdict per tape (in / out / not known, with the reason) and tables by row. usage: shape.py ROWS files...
import sys,collections
n=int(sys.argv[1]); V={}
for f in sys.argv[2:]:
    for l in open(f):
        p=l.split(' -> ')[0].split()
        if len(p)<7 or p[0]=='BAD': 
            if l.strip(): print('bad line',f,l[:80]); 
            continue
        t=tuple(p[6:]); c=p[0]
        assert len(t)==n,(f,l[:100])
        old=V.get(t)
        if old and '?' not in old[0]:
            assert '?' in c or c==old[0],(t,old,c); continue
        V[t]=(c,p[1]) if not old or '?' not in c else old
def verdict(x):
    c,e=x
    if '1' in c: return 'in'
    if '?' in c: return 'open-'+('limit' if e=='l' else 'chain')
    return 'out' if c=='00000' else 'in'
C=collections.Counter((x[0],x[1]) for x in V.values()); print(len(V),dict(C))
print(collections.Counter(verdict(x) for x in V.values()))
def sh(r): a,s=r.split('/'); k=a.count(',')+1; return '('+a+')'+('/'+s if k%2==0 and k>4 or k>4 else '')
def table(key,name,top=40):
    T=collections.defaultdict(collections.Counter)
    for t,x in V.items(): T[key(t)][verdict(x)]+=1
    print('\n'+name+': in / out / limit not known / chain not finished')
    for k,c in sorted(T.items(),key=lambda z:-z[1]['out'])[:top]: print(' ',k,c['in'],c['out'],c['open-limit'],c['open-chain'])
table(lambda t:sh(t[2]),'third row')
table(lambda t:sh(t[2])+' '+sh(t[3]),'third and fourth row',60)
def lastlimit(t):
    r=t[-1].split('/')[0].split(','); s=t[-1].split('/')[1]
    if len(r)==6 and r[:3]==['0','1','2'] and s=='3': return 'last row (0,1,2,a,..)/3, a=%s'%r[3]
    return 'other'
table(lastlimit,'last row')

# by class, and by the status of the first rows
for i,k in enumerate(['recursive','OrdZ','OrdP','OrdK','OrdC']): print(k,'yes',sum(x[0][i]=='1' for x in V.values()),'no',sum(x[0][i]=='0' for x in V.values()),'not known',sum(x[0][i]=='?' for x in V.values()))
import os
W={}
for l in open('k4.txt'):
    p=l.split(' -> ')[0].split(); W[tuple(p[6:])]=verdict((p[0],p[1]))
T=collections.defaultdict(collections.Counter)
for t,x in V.items(): T[W[t[:4]]][verdict(x)]+=1 if n>4 else 0
print('by the first four rows:',{k:dict(v) for k,v in T.items()})
S=collections.Counter(sh(t[-1]) for t,x in V.items() if verdict(x)=='out' and x[1]=='l'); print('last row of the outside tapes',S.most_common(12))
