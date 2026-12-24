"""facts.py: the facts on values of canonical sources that PROOF.md uses: in e = D_l(a,b;S): a, b and each kid are < e; the terms of S do not increase; the word is in the order of the links (each link names an event whose section is open)."""
import skel
from skel import comp,ecmp,T
tc=T['tcmp'];n=m=0
def ex(e):
    global m
    if e==0: return
    m+=1;l,a,b,S=e
    assert ecmp(a,e)<=0 and ecmp(b,e)<0 and all(o is not None and ecmp(o,e)<0 for o,_ in S),e
    assert all(tc(s,t)>=0 for s,t in zip(S,S[1:])),e
    for x in [a,b]+[o for o,_ in S]: ex(x)
def so(p):
    if p=='s': return
    if p[0]=='r': assert p[1]!='s'; return so(p[1])
    _,a,b,K,w=p;d=len(K);st=[]
    for i,x in enumerate(w):
        if x<d: st=[i]
        else:
            while st and st[-1]!=x-d: st.pop()
            assert st;st.append(i)
    assert [x for x in w if x<d]==list(range(d))
    for q in (a,b)+K: so(q)
for l in open('names.txt'):
    q=eval(l.split(' ',1)[1],{'s':'s'});n+=1;so(q);ex(comp(q,0))
print(n,'sources',m,'moves: no exception')
