import sys
sys.argv=['r1.py','8','6']
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    exec(open('r1.py').read())
print(sorted(Counter(len(P) for P in S).items()))
bad=[];tot=0;ext=0
for P in S:
    st=0;Q=P
    while case(Q) in('M','del'): Q=step(Q,0);st+=1
    if case(Q)=='limit' and Q[-1][0][3]==3:
        tot+=1
        if st: bad.append((kind(P),st,kind(Q)))
print(tot,len(bad)); print(bad[:20])
