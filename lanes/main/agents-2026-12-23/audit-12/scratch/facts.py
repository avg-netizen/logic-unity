# facts.py: smaller numbers of the notes census and outside, from the files of the census
import collections
C='census/scratch/'
def rd(f):
    V={};
    for l in open(C+f):
        if ' -> ' not in l: continue
        a,e=l.rstrip('\n').split(' -> '); p=a.split()
        t=tuple(p[6:])
        if t not in V or '?' in V[t][0]: V[t]=(p[0],p[1],int(p[2]),int(p[4]),e.strip())
    return V
v=lambda x:'in' if '1' in x[0] else 'out' if x[0]=='00000' else 'open'
V4,V5,V6=rd('k4.txt'),rd('k5.all'),rd('k6.all')
O4={t for t,x in V4.items() if v(x)=='out'}
print('four rows',collections.Counter(v(x) for x in V4.values()))
print('long4 calls',sorted(x[2] for t,x in V4.items() if v(x)=='in' and x[2]>6000), 'mid max',max(x[2] for x in V4.values() if v(x)=='in' and x[2]<6000))
out5=[t for t,x in V5.items() if v(x)=='out']; out6=[t for t,x in V6.items() if v(x)=='out']
lim=lambda t:t[-1].startswith('0,1,2,') and t[-1].count(',')==5 and t[-1].endswith('/3')
print('end letters of outside',collections.Counter(V5[t][1] for t in out5),collections.Counter(V6[t][1] for t in out6))
print('five: with limit row',sum(map(lim,out5)),'of all with such a row',sum(map(lim,V5)),'different ends',len({V5[t][4] for t in out5}),'to one of the four',sum(tuple(V5[t][4].split()) in O4 for t in out5))
print('ends all with a limit row',all(lim(tuple(V5[t][4].split())) for t in out5 if '.' not in V5[t][4]),all(lim(tuple(V6[t][4].split())) for t in out6 if '...' not in V6[t][4]),sum('...' in V6[t][4] for t in out6))
print('outside over covered beginnings',sum(v(V4[t[:4]])=='in' for t in out5),len(out5),sum(v(V5[t[:5]])=='in' for t in out6),sum(v(V4[t[:4]])=='in' for t in out6),len(out6))
print('covered over open4',sum(v(x)=='in' and v(V4[t[:4]])=='open' for V in (V5,V6) for t,x in V.items()),[sum(v(V4[t[:4]])==k for t in V) for V in (V5,V6) for k in('out','open')])
b=collections.Counter(' '.join(t[2:5]) for t,x in V6.items() if v(x)=='in' and v(V5[t[:5]])=='out'); print('covered over outside five',b)
print('OrdK, not OrdP',[' '.join(t[2:]) for t,x in V5.items() if x[0][2]!='1' and x[0][3]=='1'],[x for t,x in V5.items() if x[0][2]!='1' and x[0][3]=='1'])
print('recursive',[' '.join(t) for t,x in V6.items() if x[0][0]=='1'])
print('longest finished chain',max(x[2] for x in V5.values() if x[1] in 'zl'),max(x[2] for x in V6.values() if x[1] in 'zl'))
print('chain ends of open',collections.Counter((x[0],x[1]) for x in V5.values() if v(x)=='open'))
