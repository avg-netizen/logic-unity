import importlib.util,sys
# exact small values used: recompute with M=13 and check law (j_{n+1})(j_n x)=j_n(j x) wherever both sides are known
exec(open(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"lemma31.py")).read().split("M=13")[0])
M=13; ns=range(1,13); per={m:table_rows(m,ns) for m in range(1,M+1)}
def e(n,k):
    for m in range(1,M+1):
        z = (1<<k)%(1<<m)!=0 if n%(1<<m)==0 else (1<<k)%per[m][n]!=0
        if z: return m-1
    return None
E={n:[e(n,k) for k in range(0,13)] for n in ns}
for n in ns: print(n,E[n])
bad=ok=0
for n in range(1,12):
    for x in range(13):
        y=E[n][x]; jx=E[1][x]
        if y is None or jx is None or y>12 or jx>12: continue
        l=E[n+1][y]; r=E[n][jx]
        if l!=r: bad+=1; print('law fails',n,x,l,r)
        else: ok+=1
print(ok,bad)
