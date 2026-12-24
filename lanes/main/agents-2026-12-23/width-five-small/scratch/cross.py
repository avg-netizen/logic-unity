# cross.py: my run of the tapes of width 5 with five rows against the census of 23 December (k5.all), and the limit tapes to ask
import re,collections
C='../../census/scratch/k5.all'
def split(l):
    a,b=l.rstrip('\n').split(' -> '); i=re.search(r'0,1,2/1 ',a).start(); return a[:i].split(),a[i:],b
cen=collections.defaultdict(set); sus=collections.defaultdict(set); ce=collections.defaultdict(set)
for l in open(C):
    h,t,b=split(l); cen[t].add(h[0]); ce[t].add(h[1]); sus[t].add((h[1],h[3]))
mine={}
for l in open('e5.txt'):
    h,t,b=split(l); mine[t]=(h[0],int(h[1]),int(h[2]),b)
tab=collections.Counter(); bad=0
for t,(k,n,su,b) in mine.items():
    c=cen[t]; s='in' if any(x.startswith('01') or x=='00011' for x in c) else 'out' if '00000' in c else '?' if c else 'none'
    tab[(k,s)]+=1
    if 'z' in ce[t] and k[0] in 'LTSz':
        r=su+(k in('T+','S+')); cs={int(x[1]) for x in sus[t] if x[0]=='z'}
        if cs!={r}: bad+=1; print('DIFF',t,k,r,cs)
for x in sorted(tab.items()): print(x)
print('different ranks where the census run reaches the base:',bad)
ends=collections.Counter(b for k,n,su,b in mine.values() if k[0]=='l')
def f(t): return ''.join('('+r.split('/')[0]+')'+'/'+r.split('/')[1] for r in t.split())
open('lim5.txt','w').write('\n'.join(f(e) for e in ends)+'\n'); print(len(ends),'limit tapes')
