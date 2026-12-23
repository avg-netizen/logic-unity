from ord import *
import un
def drops(P,xs):
    while xs:
        if case(P)!='M': return True
        P=step(P,xs[0]);xs=xs[1:]
        if P is None: return False
    return False
un.drops=drops
def names(R,mx,lim,maxlen=40):
    out=[];st=[(R,())]
    while st and len(out)<lim:
        p,a=st.pop(0)
        c=case(p)
        if c=='zero' or len(a)>=mx or len(p)>maxlen: continue
        if c=='successor': out.append((a,p))
        for j in ((0,1) if c=='limit' else (0,)):
            q=step(p,j)
            if q is not None: st.append((q,a+(j,)))
    return out
def test(R,mx=22,lim=120):
    nm=[]
    for a,p in names(R,mx,lim):
        try: nm.append((a,p,rk(p[:-1],3000)))
        except (Hard,RecursionError): pass
    bad=[]
    for x in nm:
        for y in nm:
            s=un.scan(len(x[0])+len(y[0]),R,R,x[0],y[0])
            if s!=(x[2]<y[2]): bad.append((x,y,s))
    return nm,bad
if __name__=='__main__':
    n=int(sys.argv[1]);tot=0;f=0
    for h in tapes(n-1):
        if stable(h): continue
        for a in range(3,n):
            for lo in ((0,1,2,a,n,n+1),):
                R=h+((lo,3),)
                try:nm,bad=test(R)
                except (Hard,RecursionError): continue
                tot+=1
                if bad:
                    f+=1
                    x,y,s=min(bad,key=lambda b:len(b[0][0])+len(b[1][0]))
                    if f<=int(sys.argv[2]): print(show(R),'|',len(nm),'names',len(bad),'wrong |',x[0],show(x[1]),so(x[2]),'|',y[0],show(y[1]),so(y[2]),'scan',s,flush=True)
    print(n,tot,'roots',f,'with a wrong pair')
