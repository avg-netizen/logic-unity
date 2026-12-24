"""der.py: rows that hold on EVERY chart of a tape, because they follow from its rows by applying one word to another.
Places only (positions in the chart); no value of a critical point is computed or compared.
A known piece of a word: (critical place c, graph on places). Below c it is the identity. f.g has critical place f(c_g) and sends f(a) to f(b) if g sends a to b."""
import sys,os
H=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(H,'../../rows-recognized/scratch'))
import star
STEM=[((0,1,2),1),((0,1,2,3),1),((0,1,2,3,4),2)]
def piece(r,l): return (r[0],tuple((r[i],r[i+l]) for i in range(len(r)-l)))
def ap(f,x):
    if x<f[0]: return x
    return dict(f[1]).get(x)
def app(f,g):
    c=ap(f,g[0])
    if c is None: return None
    d=dict(f[1]);F=lambda x:x if x<f[0] else d.get(x)
    return (c,tuple(sorted((F(a),F(b)) for a,b in g[1] if F(a) is not None and F(b) is not None)))
def closure(P,rounds=3,cap=6000):
    S={piece(r,l) for r,l in P};old=set()
    for k in range(rounds):
        new=set()
        for f in S:
            for g in S:
                if f in old and g in old: continue
                h=app(f,g)
                if h and h[1] and h not in S: new.add(h)
            if len(S)+len(new)>cap: break
        old=set(S);S|=new
        if not new or len(S)>cap: break
    return S
def holds(S,r,l):
    c,g=piece(r,l);g=set(g)
    return any(s[0]==c and g<=set(s[1]) for s in S)
if __name__=='__main__':
    seed=STEM+[(tuple(r),l) for r,l in star.rows(0,'s')]
    print('seed',seed)
    S=closure(seed,4);print('pieces',len(S),'row 5 replaced by (0,1,2,4,5,6)/3:',holds(S,(0,1,2,4,5,6),3))
    for name,q in [('move s s () ()',('m','s','s',(),())),('move s s (s) 0',('m','s','s',('s',),(0,))),('raise(move s s () ())',('r',('m','s','s',(),())))]:
        U=STEM+[(tuple(r),l) for r,l in star.rows(0,q)];print(name,len(U),U[8:24] if len(U)<30 else '')
        for rd in (1,2,3):
            S=closure(U,rd,20000);print(' rounds',rd,'pieces',len(S))
            if len(S)>20000: break
        # copies of the seed: a row (0,1,2,a,b,b+1)/3 followed by the seed's other rows, with 3->a, 4->b
        body=seed[3:]
        for i,(r,l) in enumerate(U):
            if len(r)==6 and r[0]==0:
                a,b=r[3],r[4];m={0:0,1:1,2:2,3:a};m.update({4+k:b+k for k in range(6)})
                if b+5<=len(U)+1 and all((tuple(m[x] for x in t),s)==U[i+k] for k,(t,s) in enumerate(body)):
                    tup=[m[k] for k in range(10)]
                    print('  copy at',tup,'stem rows there:',[holds(S,tuple(m[x] for x in t),s) for t,s in STEM])
