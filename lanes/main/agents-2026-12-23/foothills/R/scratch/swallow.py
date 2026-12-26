# Kinds with bound 1 below an unlimited kind: words -> terms with the map of wordterm.py (nested collapses, only the unlimited kinds
# make levels).   python3 swallow.py B-scratch 1,u,.. L
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import wordterm as T, bounds
def run(b,L):
    N=len(b)+2; U=tuple(i for i,x in enumerate(b,1) if x=='u'); ms={i:99 if x=='u' else x for i,x in enumerate(b+[0],1)}
    W=sorted(bounds.words(N,L,ms)); V=[T.term(w,len(U),U) for w in W]
    bad=sorted([(x,y) for x,y,p,q in zip(W,W[1:],V,V[1:]) if T.S.cmp(p,q)>=0],key=lambda p:max(map(len,p)))
    print("bounds",b,"words",len(W),"wrong",len(bad),bad[:4],flush=True)
if __name__=="__main__": run([x if x=='u' else int(x) for x in sys.argv[2].split(',')],int(sys.argv[3]))
