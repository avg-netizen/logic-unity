# roots.py: E_k = base, k root rows (0,1,2,n,n+1)/2 (n=3..k+2), pair (2,k+2,k+3,k+4)/1 : width 5; its first call is isolated. Prints this call for the tape tool.
import sys
from rules import *
def E(k): return S[:2]+[((0,1,2,n,n+1),2) for n in range(3,k+3)]+[((2,k+2,k+3,k+4),1)]
def tool(P): return ''.join('('+','.join(map(str,r))+')/'+str(l) for r,l in P)
if __name__=='__main__': print(tool(call(E(int(sys.argv[1])))))
