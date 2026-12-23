# the eight five-row roots that do not pass the test: names found by random walks, with ranks where they can be evaluated
from t8 import *
LIM[0]=600
for h in tapes(4):
    if stable(h): continue
    for a in (3,4):
        R=h+(((0,1,2,a,5,6),3),);rng=random.Random(5)
        d=names2(R,rng,25,1500,400)
        r=analyse(R,random.Random(5),tries=25,mx=1500,maxlen=400,cap=80)
        print(show(R),'successor tapes met',len(d),'evaluated',r[0],'wrong at equal ranks',r[1],'reversed',r[3],flush=True)
        if r[1]: print('   ',pr(r[2])[:700])
        if r[3]: print('   ',pr(r[4])[:700])
        mem.clear();step.cache_clear()
