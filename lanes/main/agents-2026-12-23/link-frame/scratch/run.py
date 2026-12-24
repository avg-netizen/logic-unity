from rules import *
import script
from classes import colored,packed
P=S+parse('2,3,4,5/1 2,3,4,5,6/2')
def lab(P): return ('stable' if stable(P) else 'NOT stable',{1:'base',2:'drop',3:'succ',4:'LIMIT',5:'copy'}[rule(P)],'Script' if script.tape(P) else '', 'Colored' if colored(P) else '','Packed' if packed(P) else '')
k=0
while True:
    print('call',k,len(P),lab(P),show(P[3:]))
    if rule(P) in(1,4): break
    P=call(P);k+=1
L=P
print('prefixes of the limit tape:')
for n in range(5,len(L)+1): print(n,lab(L[:n]),show(L[n-1:n]))
for m in range(0,3):
    a=L[-1][0][3]; Q=L[:-1]
    for i in range(m+1):
        n=len(Q); Q=copied(Q+[((a,n+1,n+2),1)])
    # E copies the block 2^(m+1) times
    print('entry',m,len(Q),lab(Q),show(Q[5:]))
