from plain import *
G="(0,1,2,3,4,5)/3"
tex={}
def add(n,s,stem=True): tex[n]=(S if stem else [])+parse(s) if isinstance(s,str) else s
add('two',B); add('S',S); add('r2','(0,1,2,4,5)'); add('r4','(0,1,2,4,5)(3,5,6)'); add('r0','(0,1,2)(0,1,2,3)(2,3,4)',False)
add('bad','(0,1,2)(0,1,2,3)(0,1,2,3,5)',False)
add('w',G); add('w1',G+'(0,1,2,5,6)'); add('ww',G+'(0,1,2,4,5,6)/3'); add('ww4','(2,3,4,5)')
add('w2',sum([S,parse(G),parse('(0,1,2,5,6)(0,1,2,5,6,7)/3')],[])); add('wsq',G+'(0,1,2,3,5,6)/3')
add('e0',G+'(3,4,5,6)(0,1,2,5,6,7)/3'); add('e2',G+'(3,4,5,6)(0,1,2,5,6,7)/3(3,4,7,8)(0,1,2,7,8,9)/3(3,4,9,10)(0,1,2,9,10,11)/3')
add('C',E); cb=E[3:]
W=E+jump(1,cb,cb,9); add('S1',W+[link(9,len(W)+1)])
add('e0b',G+'(0,1,2,3,5,6)/3(3,5,6,7)(3,5,6,7,8)')
add('Ceps',E+eps(9))
add('z1','(2,3,4,5,6)'); tex['z1']=parse('(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,4,5)(2,3,4,5,6)')
add('Cplus',E+parse('(0,1,2,9,10)(0,1,2,9,10,11)/3 (9,10,11,12)(9,10,11,12,13)(0,1,2,9,13,14)/3 (9,13,14,15)(9,13,14,15,16)'))
add('C7',E[:7])
P=T(1)[:16]; P=call(P); P=P[:18]; P=call(P); P=P[:18]; add('epsT',P)
add('innT',P[:17]+[((0,1,2,17,18,19),3)])
add('four','(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3',False)
add('e2b',G+'(3,4,5,6)(3,4,5,6,7)(3,4,7,8)(0,1,2,7,8,9)/3(7,9,10)')
add('zeta',G+'(3,4,5,6)(3,4,5,6,7)(3,4,7,8)(0,1,2,7,8,9)/3(3,4,7,9,10)(0,1,2,7,10,11)/3')
if __name__=='__main__':
    for n,P in tex.items(): print(n,len(P),valid(P),show(P))
    for n in ('r0','r2','r4','S'): print(n,'rank, calls',finite_rank(tex[n]))
    P=tex['ww4']
    for _ in range(3): P=call(P); print('  ww4 ->',show(P))
    for i in (0,1,2): print('w call',i,finite_rank(call(tex['w'],i)), show(call(tex['w'],i)))
    print([len(T(n)) for n in range(4)],[valid(T(n)) for n in range(4)])
    open('batch.txt','w').write('\n'.join("'%s'"%show(P) for P in tex.values())+'\n')
