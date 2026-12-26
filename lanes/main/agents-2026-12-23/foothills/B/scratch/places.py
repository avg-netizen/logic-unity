"""Which places for copying let all runs end?  Letters 0..3; last letter a -> b = a-1; the copied part t is the longest end part
with at most k letters <= b (k = 0: the condition of RoadFootLetters).  Looks for a word w that comes back as an end part p+w
with all steps in between working above p only (then the run goes on for ever)."""
import sys, itertools
def place(u,b,k):
    i=len(u); c=0
    while i>0:
        if u[i-1]<=b:
            if c==k: break
            c+=1
        i-=1
    return i
def step(w,k,n):
    a=w[-1]; u=w[:-1]
    if a==0: return u,len(u)
    b=a-1; i=place(u,b,k)
    return u[:i]+(u[i:]+(b,))*n, i
def loops(w,k,maxlen,maxst):
    """depth-first over n=1,2 ; returns a run w -> p+w that never reads or changes below |p|"""
    # state: word, history: list of (word, low) where low = least place touched since
    stack=[(w,((w,10**9),))]; seen=set(); st=0
    while stack and st<maxst:
        x,h=stack.pop(); st+=1
        if not x: continue
        for n in (1,2,3):
            y,i=step(x,k,n)
            i=min(i,len(x)-1)
            if len(y)>maxlen or y in seen: continue
            seen.add(y)
            nh=tuple((v,min(l,i)) for v,l in h)
            for v,l in nh:
                if v and len(y)>len(v):
                    d=len(y)-len(v)
                    # v = q+s, y = v[:?]... end part s of v above l must come back in y above a longer common part
                    s=v[l:]
                    if s and y[len(y)-len(s):]==s and y[:l]==v[:l] : return h,v,l,y
            stack.append((y,nh+((y,10**9),)))
    return None
if __name__=="__main__":
    k=int(sys.argv[1]); top=int(sys.argv[2]); L=int(sys.argv[3]); ml=int(sys.argv[4])
    for r in range(1,L+1):
        for w in itertools.product(range(top+1),repeat=r):
            z=loops(w,k,ml,1500)
            if z:
                h,v,l,y=z
                print("k",k,"start",w,"loop from",v,"part above",l,"to",y,"after",len(h),"steps"); sys.exit()
    print("k",k,"top",top,"length",L,"no loop found")
