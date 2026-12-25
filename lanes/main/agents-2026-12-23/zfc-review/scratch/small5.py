import collections,re
def key(t): return tuple((tuple(map(int,r.split('/')[0].split(','))),int(r.split('/')[1])) for r in t)
rows=re.compile(r'\d+(?:,\d+)+/\d+')
cen=collections.defaultdict(set)
for l in open('census/scratch/k5.all'):
    t=rows.findall(l.split('->')[0])
    if len(t)!=5: continue
    cen[key(t)].add(l.split()[0])
print('census tapes',len(cen)); 
c=collections.Counter(tuple(sorted(v)) for v in cen.values()); print(c.most_common(12))
tab={}
for l in open('width-five-small/scratch/table5.txt'):
    t=rows.findall(l)
    if len(t)==5: tab[key(t)]=l.split()[:3]
print('table',len(tab),sum(v[1]=='?' for v in tab.values()))
print('table not in census',sum(k not in cen for k in tab))
S=((0,1,2),(0,1,2,3),(0,1,2,3,4))
def cov(k): return any('1' in x for x in cen.get(k,()))
# tapes with a rank of unknown value, from the notes
def T(*r): return tuple(r)
known=[S+T((0,1,2,4,5),(2,3,5,6)),S+T((0,1,3,4,5),(4,5,6)),S+T((0,1,3,4,5),(3,4,5,6)),S+T((0,1,3,4,5),(2,3,4,5,6)),S+T((3,4,5),(0,1,4,5,6)),
 S+T((2,3,4,5),(2,3,4,5,6)),S+T((2,3,4,5),(2,5,6)),S+T((2,3,4,5),(0,1,3,5,6)),S+T((2,3,4,5),(0,1,4,5,6)),S+T((2,3,4,5),(0,1,5,6)),S+T((2,3,4,5),(1,5,6)),
 S+T((0,1,4,5),(2,4,5,6)),S+T((0,1,4,5),(3,4,5,6))]
kn=set(known)
allk=set(cen)|set(tab)
w=lambda k:max(len(r) for r,_ in k)
print('width',collections.Counter(w(k) for k in allk))
six={}
for l in open('wide-side/scratch/r5.txt'):
    a=l.split(' -> ')[0]; t=rows.findall(a)
    if len(t)==5: six[key(t)]=a.split()[0]
print('runs of width 6',len(six),collections.Counter(v[0] for v in six.values()))
low=lambda k: all(len(r)<=4 for r,_ in k[:-1])   # rank_low
op=[]
for k in allk:
    if low(k): continue
    if six.get(k,'?')[0] in 'zLTS': continue
    e=tuple(r for r,_ in k)
    if cov(k): continue
    if k in tab and tab[k][1]!='?': continue
    if e in kn: continue
    op.append(k)
print('open',len(op),collections.Counter(w(k) for k in op))
d=[k for k in op if k in tab]
print('open width<=5:',len(d), 'known found', sum(tuple(r for r,_ in k) in kn for k in tab))
def pos(k): return any(len(r)==5 and r[:3]==(0,1,2) for r,_ in k[2:])
op.sort(key=lambda k:(sum(len(r) for r,_ in k),k))
print(collections.Counter(sum(len(r) for r,_ in k) for k in op))
for k in op[:12]: print(sum(len(r) for r,_ in k),w(k),pos(k),''.join('('+','.join(map(str,r))+')/'+str(s) for r,s in k),cen.get(k))
q=[k for k in op if pos(k)]
print('with (0,1,2,x,y):',len(q))
for k in q[:4]: print(sum(len(r) for r,_ in k),''.join('('+','.join(map(str,r))+')/'+str(s) for r,s in k))
F=lambda k:''.join('('+','.join(map(str,r))+')/'+str(s) for r,s in k)
ff=tuple([(0,1,2),(0,1,2,3),(0,1,2,3,4),(2,3,4,5),(0,1,2,4,5,6)])
print('F among open:',any(tuple(r for r,_ in k)==ff and k[4][1]==3 for k in op))
ns=[k for k in op if not any(len(r)>=5 and len(r)%2 for r,_ in k)]
print('open, no row of odd length >= 5:',len(ns),collections.Counter(w(k) for k in ns))
for k in ns[:3]: print(sum(len(r) for r,_ in k),F(k),cen.get(k))
n5=[k for k in op if w(k)==5 and not pos(k)]
print('open, width 5, no (0,1,2,x,y):',len(n5)); 
for k in n5[:2]: print(F(k))
print('all five-row tapes without odd rows >=5:',sum(not any(len(r)>=5 and len(r)%2 for r,_ in k) for k in allk))
print('sort by entries then text, first:',F(min((k for k in op),key=lambda k:(sum(len(r) for r,_ in k),[len(r) for r,_ in k]!=0,F(k)))))
print('overlap of the two kinds:',len(set(ns)&set(n5)),'; smallest without odd rows:',F(min(ns,key=lambda k:(sum(len(r) for r,_ in k),F(k)))))
