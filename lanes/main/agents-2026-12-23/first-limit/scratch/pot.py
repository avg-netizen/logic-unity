from lawful import *
def cc(g,n):
    k=g[n][0]
    if k in 'BRN': return 0
    if k=='F' or k=='S': return cc(g,g[n][1])
    if k=='V': return 2+cc(g,n-3)
    return 3+cc(g,n-2) if g[g[n][1]][0]=='F' else 1+cc(g,n-1)
def ee(g,n):
    k=g[n][0]
    if k in 'BRN': return 0
    if k=='F' or k=='S': return ee(g,g[n][1])
    if k=='V': t=pt(g,n-2); return n-3-t+ee(g,n-3)
    b=g[n][1]
    return b-pt(g,b)+ee(g,n-2) if g[b][0]=='F' else n-b-1+ee(g,n-1)
if __name__=='__main__':
    # blocks and general lawful tapes (R allowed)
    def exts2(g): return exts(g)+[g+(('R',),)]
    for name,ex,N in (('blocks',exts,9),('all',exts2,8)):
        lev=[(None,('B',),('B',),('R',))]
        for r in range(4,N+1):
            lev=[h for g in lev for h in ex(g)]
            bad=eq=0; mc=me=0
            for g in lev:
                c,q=run(tape(g)); a,b=cc(g,r),ee(g,r)
                if name=='blocks' and (c>a or len(q)!=r+b): bad+=1; w=g
                if name=='all' and (c>a or len(q)!=r+b): bad+=1; w=g
                eq+= c==a; mc=max(mc,a); me=max(me,b)
            print(name,r,len(lev),'bad',bad,'calls exact',eq,'max',mc,me,(w[4:] if bad else ''),flush=True)
