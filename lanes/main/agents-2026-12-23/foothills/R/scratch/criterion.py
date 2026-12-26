# The criterion for reached words with jumps <= 2 (NOTE.md, section 10), against the test by calls.
#   python3 criterion.py B-scratch m L     all words 0 ... with jumps <= 2 and length <= L, first letter alone at the bottom or repeated
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
from ladder import par, jump, step
from reachtwo import std
def limit(u,b,m,n):
    """what the word u + (b+1) runs into: the letters behind u + (b,), n of them"""
    w=u+(b+1,); k=3
    while True:
        y=step(w,k,m)
        if len(y)>len(u)+1+n or k>60: return y[len(u)+1:len(u)+1+n]
        k+=k
def ok(x,m):
    """for each place with letter b where b+1 would also be reached: the rest lies below the limit of b+1"""
    top=2
    for i in range(1,len(x)):
        u,b=x[:i],x[i]
        for a in range(b+1,u[-1]+3):
            if not all_ok.get(u+(a,)): continue
            if a==b+1 and not x[i+1:]<limit(u,b,m,len(x)+2)[:len(x)+2]: return False
        if b>u[-1]+2: return False
    return True
all_ok={}
if __name__=="__main__":
    m,L=int(sys.argv[2]),int(sys.argv[3]); lay=[(0,)]; all_ok[(0,)]=True; bad=[]; n=0
    for r in range(L-1):
        new=[]
        for w in lay:
            for a in range(w[-1]+2,-1,-1):
                x=w+(a,); v=ok(x,m); all_ok[x]=v; n+=1
                if v!=std(x,3,m): bad.append(x)
                if v: new.append(x)
        lay=new
    print("m",m,"length <=",L,"words",n,"criterion and calls differ",len(bad),bad[:3])
