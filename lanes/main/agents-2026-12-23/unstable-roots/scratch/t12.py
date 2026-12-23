from ord import *
def T(s):
    P=base
    for q in s.split():
        a,l=q.split('/');P+=((tuple(map(int,a.strip('()').split(','))),int(l)),)
    return P
LIM[0]=400
for s in ('(0,3,4)/1 (0,3,4,5)/1 (0,2,4,5,6)/2 (0,1,2,6,7)/2 (0,2,3,5,6,7,8)/3','(1,3,4)/1 (1,3,4,5)/1 (0,2,3,4,5,6)/2 (0,1,2,6,7)/2 (0,1,2,5,6,7,8)/3'):
    P=T(s);print(show(P),so(rk(P,9999)),so(rk(comp(P),9999)))
    x=P
    while case(x)!='zero': print('   ',case(x),show(x),so(rk(x))) ;x=step(x,0)
    for a in range(3,8):
        L=P+(((0,1,2,a,8,9),3),)
        o=[]
        for j in range(3):
            try:o.append(so(rk(step(L,j),20000)))
            except(Hard,RecursionError):o.append('?')
        print(a,o)
