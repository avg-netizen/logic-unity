"""Gain-2 strictness probe (draft I1-GAIN2-CALIBRATION-draft.md): the request-grammar
Move/Lim rules of DeepRequestsSyntax.lean, applied at the roots from block. Search over the
limit-child indices of the first <= 8 limits (0 or 1; later limits index 1), size cap 1500,
400 steps: which choices reach wrap(copy(copy nil k) k)? Run: python3 -I this_file."""
import sys
NIL=('nil',)
UNDER={'roots':'kids','kids':'items','items':'items','forest':'items','body':'items'}
def node(i,k): return ('node',i,k)
def lift(a,d,t):
    tg=t[0]
    if tg in ('nil','kf'): return t
    if tg=='req': return ('req', t[1] if t[1]<a else t[1]+d, lift(a,d,t[2]), lift(a,d,t[3]))
    if tg=='om': return ('om',lift(a,d,t[1]))
    return (tg,lift(a,d,t[1]),lift(a,d,t[2]))
def X(form,i,k,zone):
    if form is not None: return ('req',form,i,k)
    if zone in ('items','forest','body'): return ('node',i,k)
    return i
def rep(h,n,x):
    for _ in range(n): x=h(x)
    return x
def classify(t,zone,fs,own):
    tg=t[0]
    if tg=='nil': return ('nil',)
    if tg=='node':
        i,k=t[1],t[2]
        r=classify(k,UNDER[zone],fs,None)
        if r[0]=='nil': return ('leaf',i)
        if r[0]=='leaf':
            j=r[1]; return ('lim',lambda m: rep(lambda x: node(x,j),2**m,i),'nodeLeaf')
        if r[0]=='move': return ('move',node(i,r[1]),r[2])
        f=r[1]; return ('lim',lambda m: node(i,f(m)),r[2])
    if tg=='req':
        c,i,k=t[1],t[2],t[3]
        r=classify(k,'items',fs,c)
        if r[0]=='nil':
            F=fs[c]; return ('move',X(F[0],i,lift(c,len(fs)-c,F[1]),zone),'reqLeaf')
        if r[0]=='leaf':
            j=r[1]; return ('lim',lambda m: rep(lambda x: ('req',c,x,j),2**m,i),'reqLeafLim')
        if r[0]=='move': return ('move',('req',c,i,r[1]),r[2])
        f=r[1]; return ('lim',lambda m: ('req',c,i,f(m)),r[2])
    if tg=='unit':
        i,l=t[1],t[2]
        r=classify(l,'forest',fs+[(own,i)],own)
        if r[0]=='nil': return ('move',X(own,i,i,'items'),'unit0')
        if r[0]=='leaf':
            j=r[1]; return ('lim',lambda m: rep(lambda x: ('unit',x,j),2**m,i),'unitLeaf')
        if r[0]=='move': return ('move',('unit',i,r[1]),r[2])
        f=r[1]; return ('lim',lambda m: ('unit',i,f(m)),r[2])
    if tg=='mark':
        l,b=t[1],t[2]
        r=classify(b,'body',fs,own)
        if r[0]=='nil':
            F=fs[-1]; return ('move',X(F[0],l,lift(len(fs)-1,1,F[1]),'forest'),'mark0')
        if r[0]=='leaf':
            j=r[1]; return ('lim',lambda m: rep(lambda x: ('mark',x,j),2**m,l),'markLeaf')
        if r[0]=='move': return ('move',('mark',l,r[1]),r[2])
        f=r[1]; return ('lim',lambda m: ('mark',l,f(m)),r[2])
    if tg=='copy':
        b,k=t[1],t[2]
        r=classify(k,'items',fs,len(fs)-1)
        if r[0]=='nil':
            F=fs[-1]; return ('move',X(F[0],b,lift(len(fs)-1,1,F[1]),'body'),'copy')
        if r[0]=='leaf':
            j=r[1]; return ('lim',lambda m: rep(lambda x: ('copy',x,j),2**m,b),'copyLeaf')
        if r[0]=='move': return ('move',('copy',b,r[1]),r[2])
        f=r[1]; return ('lim',lambda m: ('copy',b,f(m)),r[2])
    if tg=='kf':
        F=fs[-1]; return ('move',('mark',NIL,('copy',NIL,X(F[0],NIL,lift(len(fs)-1,1,F[1]),'body'))),'kf')
    raise ValueError(t)
def show(t):
    tg=t[0]
    if tg=='nil': return '∅'
    if tg=='kf': return 'kf'
    if tg=='req': return f'req{t[1]}({show(t[2])},{show(t[3])})'
    return f'{tg}({show(t[1])},{show(t[2])})'
def wrap(b): return node(NIL,node(NIL,('unit',NIL,('mark',('kf',),b))))
Kp=('unit',NIL,('mark',NIL,('copy',NIL,node(NIL,NIL))))
block=wrap(('copy',NIL,Kp))
def body(t):
    try:
        assert t[0]=='node' and t[1]==NIL and t[2][0]=='node' and t[2][1]==NIL
        u=t[2][2]; assert u[0]=='unit' and u[1]==NIL and u[2][0]=='mark' and u[2][1]==('kf',)
        return u[2][2]
    except Exception: return None
def size(t):
    st=[t]; n=0
    while st:
        x=st.pop(); n+=1
        if x[0] in ('nil','kf'): continue
        if x[0]=='req': st+= [x[2],x[3]]
        else: st+=[x[1],x[2]]
    return n
def run(choices,maxn=300,cap=3000):
    t=block; it=iter(choices); log=[]
    for n in range(maxn):
        b=body(t)
        if b is None: return 'lostwrap',n,log,t
        if b[0]=='copy' and b[1][0]=='copy' and b[1][1]==NIL and b[1][2]==b[2]:
            return 'NESTED',n,log,t
        r=classify(t,'roots',[],None)
        if r[0] in ('nil','leaf'): return 'end',n,log,t
        if r[0]=='move': t=r[1]; log.append(('M',r[2]))
        else:
            m=next(it,1); t=r[1](m); log.append(('L',r[2],m))
        if size(t)>cap: return 'big',n,log,t
    return 'cap',maxn,log,t
if __name__ == '__main__':
    import itertools
    best = {}
    for Ln in range(1, 9):
        for ch in itertools.product([0, 1], repeat=Ln):
            res, n, log, t = run(list(ch) + [1] * 300, maxn=400, cap=1500)
            if res == 'NESTED' and t[2][2][2][2][2][0] == 'req':
                used = tuple(x[2] for x in log if x[0] == 'L')
                best.setdefault(used, (used.count(0), n))
    for k, v in sorted(best.items(), key=lambda kv: kv[1]):
        print('index-0 uses', v[0], 'steps', v[1], 'limit indices', k)
