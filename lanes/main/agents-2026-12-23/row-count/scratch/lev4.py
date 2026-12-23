from lev2 import *
def rep(M,ab):
    s,T=multi(M,ab); z=nr(s); print('==',M,ab,T,'z',z,ok(s)); 
    if not ok(s): return
    for t in T:
        x=s+' S%d,%d'%(t,z)
        if not ok(x): print(t,'not'); continue
        k=kids(mk(x)); print(t,len(k),k[-12:])
        for u in T:
            y=x+' S%d,%d'%(u,z+1)
            if ok(y):
                k=kids(mk(y)); print('    then',u,len(k),k[-4:], [v for v in T for w in T if ok(y+' S%d,%d'%(v,z)) and ok(y+' S%d,%d'%(v,z)+' S%d,%d'%(w,z+3))])
rep(4,[(3,1),(0,0)]); rep(5,[(4,3),(2,1)]); rep(5,[(4,3),(2,0)]); rep(5,[(4,2),(1,0)])
