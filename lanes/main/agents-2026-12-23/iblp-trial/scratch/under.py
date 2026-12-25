"""which rows can stand after a prefix in the cone: the chains of first rows, starting from D (each new tape is reached by calls: the prefix with its next row is a beginning of a call,
and the rest is removed by calls since a tape whose last rows are reduced ends in its beginning)"""
from inv import *
def follow(target):
    """walk down from D: at each stage the tape agrees with the target on n rows and has a row >= the target's row n+1; report where it gets stuck"""
    p=DD;k=0
    while p!=target and k<100000:
        n=0
        while n<min(len(p[0]),len(target[0])) and p[0][n]==target[0][n] and p[1][n]==target[1][n]: n+=1
        if n==len(p[0]): return 'below: stuck at a proper beginning of the target',k,sh(p)
        if len(p[0])>n+1: q=(p[0][:n+1],p[1][:n+1])   # drop the later rows (reached by calls, since each cone ends)
        elif n==len(target[0]): q=(p[0][:n],p[1][:n])
        else:
            c=B.case(p)
            if c=='zero': return 'zero',k
            q=call(p,1)
            if c in('del','successor'): return 'row vanishes: target row not met',k,sh(p)
        p=q;k+=1
    return 'reached',k
if __name__=='__main__':
    f=lambda *r:T(*r)
    L={'C8 (rank C)':C8,'p_EP':B.P_EP,'f((0,0)(1,1))':f((0,1,2,3,4,5),(3,4,5,6),(3,4,5,6,7)),
       'f((0,0)(1,1)(2,1))':f((0,1,2,3,4,5),(3,4,5,6),(3,4,5,6,7),(3,4,5,6,7,8),(3,4,5,8,9))}
    sys.path.insert(0,'/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/matrix-tapes/scratch')
    import rep
    for A in [((0,0),(1,1),(2,2)),((0,0),(1,1),(2,2),(3,3)),((0,0),(1,1),(2,2),(3,3),(4,4))]: L['f(%s)'%ms(A)]=rep.build(A)
    for n,t in L.items(): print(n,sh(t),follow(t))
