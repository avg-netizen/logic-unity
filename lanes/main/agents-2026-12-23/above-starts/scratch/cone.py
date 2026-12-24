# cone.py: tapes below the limit tape, smallest first. Every line follows from the one before by calls or cutting.
from rules import *
import script
from classes import colored,packed
from run import lab
def go(name,P,n=60,quiet=False):
    k=0; Q=P
    while rule(Q) not in(1,4) and k<n and len(Q)<400:
        Q=call(Q); k+=1
        if not quiet and k<=6: print('    call',k,len(Q),lab(Q)[1:],show(Q[3:])[:330])
        if script.tape(Q) if len(Q)<30 else False: print('    SCRIPT at',k); break
    print(name,'after',k,'calls',lab(Q)[:2],len(Q),'rows',show(Q[3:])[:300])
    return Q
F=S+parse('2,3,4,5/1 0,1,2,4,5,6/3')
if __name__=='__main__':
    for t in ['0,1,2,4,6,7/3','0,1,2,5,6,7/3','2,3,6,7/1','0,1,2,3,6,7/3','0,1,2,6,7/2','3,6,7/1','3,4,5,6/1','4,5,6/1']:
        print('F +',t); go('  end',F+parse(t))
    X=F+parse('2,3,6,7/1')
    from classes import reach2
    L=S+parse('2,3,4,5/1 0,1,2,4,5,6/3 0,1,2,3,4,5,6,7/4 0,1,2,6,7,8/3')
    P=S+parse('2,3,4,5/1 2,3,4,5,6/2')
    for n,T in (('limit tape L',L),('F + (4,5,6,7)',F+parse('4,5,6,7/1')),('F + node 4',F+parse('0,1,2,4,6,7/3')),('X = F + (2,3,6,7)',X)):
        print(n,'reached from P after',reach2(P,T,3000),'; reaches P back:',reach2(T,P,3000))
