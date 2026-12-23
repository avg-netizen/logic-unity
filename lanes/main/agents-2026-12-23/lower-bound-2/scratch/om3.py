import sys
def lim(s,n): return '(0,1,2,%d,%d,%d)/3'%(s,n,n+1)
def st(j): return '(3,4,%d,%d)'%(j,j+1)
H='(0,1,2)(0,1,2,3)(0,1,2,3,4)'+lim(3,4)+'(3,4,5,6)'+lim(5,6)
def fam(q):
    o=H+st(7)+''.join(lim(7,8+i) for i in range(q+1)); J=9+q
    o+=st(J)+lim(J,J+1)+lim(J,J+2)+st(J+3)+lim(J+3,J+4)+st(J+5); n=J+5
    return o+'(3,4,7,8,%d,%d,%d,%d,%d,%d)/5'%(J+1,J+2,J+3,J+5,n+1,n+2)
def fam_odd(q):
    o=H+st(7)+''.join(lim(7,8+i) for i in range(q+1)); J=9+q
    o+=st(J)+lim(J,J+1)+st(J+2)+lim(J+2,J+3)+st(J+4); n=J+4
    return o+'(3,4,7,8,%d,%d,%d,%d,%d)/4'%(J+1,J+2,J+4,n+1,n+2)
for q in map(int,sys.argv[1:]): print(fam(q)); print(fam_odd(q))
