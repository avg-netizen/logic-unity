from law import *
def place(X,d,cut):
    seen=set();todo=[X[:d+1]]
    while todo:
        p=todo.pop()
        if p in seen or len(p)<=d or p[:d]!=cut: continue
        seen.add(p)
        for j in range(4):
            q=step(p,j)
            if q is not None: todo.append(q[:d+1])
    return sorted(p[-1] for p in seen)
for a in (3,4):
    L=base+(((0,1,2,3,4),2),((0,1,3,4,5),2),((0,1,2,a,5,6),3))
    Y=[step(step(L,m),0) for m in range(4)]
    for m in range(4):
        p=step(L,m);s=0;mn=999;first=None
        while case(p) not in('limit','zero') and s<20000 and len(p)<900:
            p=step(p,0);s+=1;mn=min(mn,len(p))
            if first is None: first=p
        print(a,'child',m,'len',len(step(L,m)),'steps to first limit',s,case(p),len(p),'min len',mn)
    for i in range(4):
        for j in range(i+1,4):
            d=0
            while Y[i][d]==Y[j][d]: d+=1
            print(a,(i,j),'common',d,'low side',place(Y[i],d,Y[i][:d]),'high side',place(Y[j],d,Y[j][:d]))
