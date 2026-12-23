from un import *
for p in tapes(4):
    if stable(p): continue
    for nm,q in (('P ',p),('cP',comp(p))):
        out=[];x=q;n=0;cs=''
        while case(x)!='zero' and n<3000 and len(x)<300 and case(x)!='limit':
            cs+={'M':'M','del':'d','successor':'s'}[case(x)]; x=step(x,0);n+=1
        print(nm,show(q),'->',cs[:60],n,case(x),len(x),show(x)[:200])
