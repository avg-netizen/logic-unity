# cmp.py cwlog ranklog: compares the order of the values from cw.py with the ranks from pq (RANK=1)
import sys
v={}; r={}
for l in open(sys.argv[1]):
    w=l.split()
    if l.startswith('(0,0)') : v[w[0]]=(int(w[1]),int(w[2]),l.split(None,3)[3].strip())
for l in open(sys.argv[2]):
    if l.startswith('rank '): w=l.split(); r[w[2]]=int(w[1])
k=[m for m in v if m in r]; bad=0; lt=eq=0
for i,a in enumerate(k):
    for b in k[:i]:
        x=(v[a][:2]>v[b][:2])-(v[a][:2]<v[b][:2]); y=(r[a]>r[b])-(r[a]<r[b])
        if x!=y:
            bad+=1
            if bad<200: print('differ',a,r[a],v[a],'|',b,r[b],v[b])
        elif x: lt+=1
        else: eq+=1
print('patterns compared',len(k),'different values',len({v[a][:2] for a in k}),'classes',len({r[a] for a in k}),'pairs: strict',lt,'equal',eq,'differ',bad)
