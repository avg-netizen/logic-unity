# counts.py: my list of all valid tapes with 5 rows and width 5 (tapes5.txt, from Count.tapes) against table5.txt and open85.txt
import collections,re
D='../../'
mine=[l.strip() for l in open('tapes5.txt') if l.strip()]
tab={}
for l in open(D+'width-five-small/scratch/table5.txt'):
    f=l.split(' '); i=next(k for k,x in enumerate(f) if x.startswith('0,1,2/')); tab[' '.join(f[i:]).strip()]=(f[0],f[1])
op=[ ' '.join(l.split()[3:]) for l in open(D+'width-five-85/scratch/open85.txt')]
print('mine',len(mine),len(set(mine)),'table',len(tab),'same set',set(mine)==set(tab))
new=lambda t:any(r.startswith('0,1,2,') and len(r.split('/')[0].split(','))==5 for r in t.split())
print('mark + in the table = has a row (0,1,2,x,y):',all((tab[t][0]=='+')==new(t) for t in mine))
q={t for t in mine if tab[t][1]=='?'}
print('open in the table',len(q),'with',sum(map(new,q)),'without',sum(not new(t) for t in q),'; open85 the same as those with:',set(op)=={t for t in q if new(t)})
S='0,1,2/1 0,1,2,3/1 0,1,2,3,4/2 '
one={S+'0,1,4,5/1 2,4,5,6/1',S+'0,1,4,5/1 3,4,5,6/1'}
five={S+x for x in('0,1,2,4,5/2 2,3,5,6/1','0,1,3,4,5/2 4,5,6/1','0,1,3,4,5/2 3,4,5,6/1','0,1,3,4,5/2 2,3,4,5,6/2','3,4,5/1 0,1,4,5,6/2')}
B='0,1,2/1 0,1,2,3/1 '
six={S+'2,4,5/1 '+x for x in('4,5,6/1','3,4,5,6/1','2,4,5,6/1')}|{B+'0,1,3,4/1 0,1,2,4,5/2 '+x for x in('2,3,4,5,6/2','3,5,6/1')}|{B+'2,3,4/1 0,1,2,4,5/2 3,5,6/1'}
cand={S+'2,3,4,5/1 '+x for x in('0,1,4,5,6/2','2,3,4,5,6/2')}
print('ones, five, six, candidates among the open 85:',one<=q,five<=q,six<=q,cand<=q,'; six disjoint from the seven',not six&(one|five))
rest=q-one; print('without a value',len(rest),'=',len(five),'+',len(rest-five),'; with a row',sum(map(new,rest)),'; open there',sum(map(new,rest-five)),'; with a value',len(mine)-len(rest))
print('ranks with a row:',collections.Counter(tab[t][1] for t in mine if new(t)))
for x in('4,5,6/1','2,3,5,6/1'): print('S(2,3,4,5)',x,tab[S+'2,3,4,5/1 '+x])
low=open(D+'width-five-85/scratch/low.txt').read(); print('lines "top" in low.txt',len(re.findall(r'^\s+top ',low,re.M)))
