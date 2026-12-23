from survey import *
mod,cm,kind,name,E,M,fam,hand=data()
col=[n for n,_ in groups()[1][2]]
cr=set()
for i,n in fam.items():
    if n in col:
        for x,j in hand[i]: cr|=reach(E,j)
cu={cm[j] for j in cr}
mr=set()
for g,x,j in M: mr|=reach(E,j)
mu={cm[j] for j in mr}
by=collections.defaultdict(set)
for j,e in enumerate(E):
    for k in e:
        if cm[j]!=cm[k]: by[cm[k]].add(cm[j])
L={i:sum(1 for _ in open(R+'lean/'+mod[i][0].replace('.','/')+'.lean')) for i in fam}
print('used',len(fam.keys()&mu),'collections only',len((fam.keys()&cu)-mu),'neither',len(fam.keys()-cu-mu), 'lines',sum(L.values()),sum(L[i] for i in fam if i not in mu),sum(L[i] for i in fam if i not in mu and i not in cu))
print('hand theorems',sum(len(h) for h in hand.values()),'reached',sum(j in mr for h in hand.values() for _,j in h),'reached or col',sum(j in mr or j in cr for h in hand.values() for _,j in h))
for i,n in fam.items():
    if i in mu: continue
    u=sorted(mod[k][0].split('.')[-1].replace('RoadCrossRoot','') for k in by[i])
    print(n,'C' if i in cu else '-',L[i],len(hand[i]),'by',len(u),' '.join(u[:5]))
print('PARTLY')
for i,n in fam.items():
    if i in mu:
        h=hand[i];r=sum(j in mr for _,j in h)
        if len(h)>=8 and r<=len(h)*0.25: print(n,r,len(h),L[i],'C' if any(j in cr for _,j in h if j not in mr) else '')
