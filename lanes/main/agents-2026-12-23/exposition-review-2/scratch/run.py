from ex import *
def run(P,k,t,d):
    s=0
    while rule(P)!=1:
        r=rule(P); P=call(P,k if r==4 else 0); s+=1; k+= 1 if r==3 else d if r==4 else t
    return s,k
for n in ('S','r2','w','w1','w2','wsq'):
    print(n,'all counted from 0:',run(tex[n],0,1,1),' only rule 3, from 0,1:',run(tex[n],0,0,0),run(tex[n],1,0,0) if n in('S','r2','w','w1') else '')
P=tex['ww4']; print('ww4',run(tex['ww4'],0,0,0),'ww',run(tex['ww'],0,0,0))
