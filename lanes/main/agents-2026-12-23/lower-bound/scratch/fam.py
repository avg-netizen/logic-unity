def lim(s,n): return '(0,1,2,%d,%d,%d)/3'%(s,n,n+1)
def fam(q):
    o='(0,1,2)(0,1,2,3)(0,1,2,3,4)'+lim(3,4)+'(3,4,5,6)'+lim(5,6)+'(3,4,7,8)'+lim(7,8)+lim(7,9)+lim(9,10)+lim(10,11)+lim(11,12)
    for i in range(q): o+=lim(9,13+i)
    J=13+q
    o+='(3,4,%d,%d)'%(J,J+1)+lim(J,J+1)+lim(J,J+2)+lim(J+2,J+3)+lim(J+3,J+4)+lim(J+4,J+5)+lim(J,J+6)+lim(J+6,J+7)
    n=J+7
    return o+'(3,4,9,13,%d,%d,%d,%d,%d,%d)/5'%(J+1,J+5,J+6,J+7,n+1,n+2)
for q in (1,2,3,5): print(fam(q))
