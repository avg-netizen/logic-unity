# table.py: joins e5.txt (runs, theorems), lim5.out (tape tool) and the Seated runs into table5.txt, one line per tape: rank or ?, source, tape.
import re,collections
A={}
for q in re.split(r'(?m)^== ',open('lim5.out').read())[1:]:
    t=q.split('\n')[0].replace(' --limit 60',''); r=re.search(r'(?m)^rank: (.*)$',q); n=re.search(r'(?m)^name of the rank: (.*)$',q)
    A[t]='N7' if n else (re.sub(r' .*below.*','',r.group(1)).strip() if r else '?')
f=lambda x:''.join('('+r.split('/')[0]+')/'+r.split('/')[1] for r in x.split())
key={'0,1,2/1 0,1,2,3/1 0,1,2,3,4/2 2,3,4,5/1 2,3,5,6/1','0,1,2/1 0,1,2,3/1 0,1,2,3,4/2 2,3,4,5/1 4,5,6/1'}
T=collections.Counter(); out=[]
for l in open('e5.txt'):
    a,b=l.rstrip('\n').split(' -> '); a=a.split(); c=a[0]; su=int(a[2]); t=' '.join(a[4:]); plus=re.search(r' 0,1,2,\d,\d/2',t) is not None
    if t in key: v,s='>=C','starter'
    elif c[0]=='l': v=A[f(b)]; s='tool' if v!='?' else 'limit'; v=v if su==0 or v=='?' else v+'+%d'%su
    elif c[0]=='z': v,s=str(su),'run'
    elif c[0]=='L': v,s=str(su),'rank_low'
    elif c[0]=='T': v,s=str(su+(c[1]=='+')),'Tri'
    elif c[0]=='S': v,s=('1','run') if '0,1,4,5/1' not in t else ('?','Seated')
    else: v,s='?','budget'
    T[(plus,v,s)]+=1; out.append((plus,v,s,t))
open('table5.txt','w').write('\n'.join('%s %s %s %s'%('+' if p else '0',v,s,t) for p,v,s,t in out)+'\n')
for p in (True,False):
    print('with' if p else 'without','a row (0,1,2,x,y):',sum(n for k,n in T.items() if k[0]==p),'tapes; no value:',sum(n for k,n in T.items() if k[0]==p and k[1]=='?'))
    d=collections.defaultdict(dict)
    for (q,v,s),n in T.items():
        if q==p: d[v][s]=n
    for v,x in sorted(d.items(),key=lambda y:-sum(y[1].values())): print('  ',v.ljust(10),sum(x.values()),x)
for v in ('w^(w*2)','w^w*2','w^w+1','w^(w^w)','e_0','N7','>=C','257','256'): print(v,[t for p,w,s,t in out if w==v])
U=[(t.count(',')+5,[tuple(map(int,r.split('/')[0].split(','))) for r in t.split()],p,s,t) for p,v,s,t in out if v=='?']; U.sort()
print('smallest without an answer:',[(u[0],u[4],u[3]) for u in U if u[2]][:2],collections.Counter((u[0],u[2]) for u in U))
# Correction of 24 December, later: the two tapes marked '? Seated' have rank 1 (RoadRankFiveRows.seat_one, seat_one').
