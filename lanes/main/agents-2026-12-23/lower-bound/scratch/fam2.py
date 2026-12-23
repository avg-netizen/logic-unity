import sys
def lim(s,n): return '(0,1,2,%d,%d,%d)/3'%(s,n,n+1)
def fam(q):
    o='(0,1,2)(0,1,2,3)(0,1,2,3,4)'+lim(3,4)+'(3,4,5,6)'+lim(5,6)
    o+='(3,4,7,8)'+lim(7,8)+lim(7,9)+lim(9,10)+lim(10,11)+lim(11,12)
    for i in range(q): o+=lim(7,13+i)
    J=13+q
    o+='(3,4,%d,%d)'%(J,J+1)+lim(J,J+1)+lim(J,J+2)+lim(J+2,J+3)
    n=J+3
    return o+'(3,4,7,13,%d,%d,%d,%d,%d)/4'%(J+1,J+2,J+3,n+1,n+2)
for q in map(int,sys.argv[1:]): print(fam(q))
