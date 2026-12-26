# Control for wordterm.py: the words of one system with the code of a smaller one must give wrong pairs.  python3 wordctl.py B-scratch
import sys
sys.dont_write_bytecode=True
from wordterm import *
def run(N,L,U,V):
    W=sorted(words(N,L,U)); K=len(V); n=0; e=0; first=None
    for x,y in zip(W,W[1:]):
        try: c=S.cmp(term(x,K,V),term(y,K,V))>=0
        except AssertionError: e+=1; continue
        if c: n+=1; first=min([z for z in (first,(max(len(x),len(y)),x,y)) if z])
    print("words of",U,"code of",V,"start",(0,N),"words",len(W),"wrong",n,"not defined",e,"first",first,flush=True)
if __name__=="__main__":
    for a in ((3,7,(1,),()),(4,6,(2,),(1,)),(4,6,(1,2),(2,)),(4,6,(1,2),(1,)),(4,6,(1,2),())): run(*a)
