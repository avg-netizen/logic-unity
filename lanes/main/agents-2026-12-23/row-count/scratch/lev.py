from tops2 import *
def nr(s): return len(s.split())
def level(s,t,npairs):  # append F t K F t ... F t with npairs
    for i in range(npairs): s+=' F%d'%t; s+=' K%d'%nr(s)
    return s+' F%d'%t
def up(s,t,stuff):      # S t z @y, stuff, K y @t'
    z=nr(s); s+=' S%d,%d'%(t,z); y=z+1; s=stuff(s,y,t); s+=' K%d'%y; return s,nr(s)
def st_pairs(a):
    def f(s,y,t):
        s+=' K%d'%y; return level(s,y+1,a)
    return f
def none(s,y,t): return s
if __name__=='__main__':
    base='B B R N3 K4'
    for M,a,b in ((3,0,0),(3,0,1),(3,0,2),(3,1,0),(3,1,1),(4,0,3),(4,1,2),(4,1,3),(5,0,5)):
        s=level(base,5,M); s1,t2=up(s,5,st_pairs(a)); s2=level(s1,t2,b)
        r=member(mk(s1))[0],member(mk(s2))[0]
        print((M,a,b),r,s1,'t2',t2,(kids(mk(s2)) if r[1] else ''))
