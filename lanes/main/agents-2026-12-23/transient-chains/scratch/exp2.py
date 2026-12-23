from bp import *
import time
def rowsat(i):
    for k in range(1,i+1):
        for s in itertools.combinations(range(0,i),k):
            t=s+(i,i+1)
            for l in steps(len(t)): yield (t,l)
def run(p,cap,ml):
    n=0;m=len(p)
    while case(p)=='M' and n<cap and len(p)<ml: p=M(p);n+=1;m=max(m,len(p))
    return n,m,case(p),p
if __name__=='__main__':
  t0=time.time()
  for n in (3,4):
      res=[]
      for rs in itertools.product(*[list(rowsat(i)) for i in range(3,n+1)]):
          p=base+rs
          a,m,c,q=run(p,400 if n==4 else 5000,1500)
          res.append((a,m,c,rs))
          if time.time()-t0>50: break
      res.sort(key=lambda r:(-r[0],-r[1]))
      print(n,len(res)); 
      for r in res[:12]: print(r)
      print("unfinished",sum(r[2]=='M' for r in res))
  
