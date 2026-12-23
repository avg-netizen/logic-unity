from tops2 import *
import sys
s,T=build([3,1]); z0=len(s.split()); print(s,T,z0)
def show(x,d,ind=''):
    K=kids(mk(x)) or []
    print(ind+x.split()[-1],len(K),K if len(K)<40 else '')
    if d: 
        for k in K: 
            if k[0] in 'SFKNV' and (k[0] in 'V' or int(k[1:].split(',')[-1])>=14): show(x+' '+k,d-1,ind+'  ')
show(s+' S14,17',2)
