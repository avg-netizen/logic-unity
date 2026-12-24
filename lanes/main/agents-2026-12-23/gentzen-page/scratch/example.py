# example.py: the worked example of the page, with the functions of gentzen-rca/scratch/proto-env.py (a computation)
import os,sys
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../gentzen-rca/scratch'))
s=open('proto-env.py').read(); s=s[:s.index("cnt={}; steps=coll=0")]
sys.argv=['x','0','0']; exec(s)
def on(a):                # notation: tuple of exponents, decreasing
    if a==(): return '0'
    out=[]; i=0
    while i<len(a):
        j=i
        while j<len(a) and a[j]==a[i]: j+=1
        e,c=a[i],j-i; i=j
        if e==(): out.append(str(c)); continue
        b='ω' if e==((),) else 'ω^(%s)'%on(e)
        out.append(b+('·%d'%c if c>1 else ''))
    return ' + '.join(out)
def tm(t):
    k=t[0]
    return str(t[1]) if k=='c' else 'a' if k=='f' else 'x' if k=='b' else 'S'+tm(t[1]) if k=='S' else tm(t[1])+k+tm(t[2])
def fm(A):
    k=A[0]
    return tm(A[1])+('=' if k=='=' else '≠')+tm(A[2]) if k in '=!' else ('∀x ' if k=='A' else '∃x ')+fm(A[1])
def dn_(d): return {'ax':'axiom','ind':'ind','all':'∀','ex':'∃','K':'cut'}[d[0]]+('' if d[0]!='ax' else '{'+', '.join(map(fm,shape(*d[1:])))+'}')
def show(T):
    if T[0]=='sL': return '⟨'+dn_(T[1])+(', a:=%d'%dict(T[2])[0] if 0 in dict(T[2]) else '')+'⟩'
    if T[0]=='sR': return 'R('+show(T[1])+')'
    return 'Cut[%s](%s ; %s)'%(fm(T[1]),show(T[2]),show(T[3]))
x=('b',0); a=('f',0); one=S(Z); F=('=',x,x); C=('A',F)
ind=('ind',F,0,a,('ax',1,Z,Z,Z,Z),('ax',1,Z,S(a),Z,Z)); al=('all',F,0,ind); ex=('ex',neg(F),one,('ax',0,one,one,Z,Z)); d=('K',C,al,ex)
assert der(d)
for n,e in [('ind',ind),('all',al),('ex',ex),('cut',d)]: print(n,'| end sequent',sorted(map(fm,need(e))),'| notation',on(dO(e)),'| rank bound',dg(e))
T=('sR',('sL',d,())); K=['axiom','∧/∀','∨/∃','repetition','cut']
for i in range(20):
    h=hdr(T); print(i,'|',show(T),'|',on(tO(T)),'| rank bound',tg(T),'| end sequent',sorted(map(fm,InS(T))),'| last rule:',K[h[0]],fm(h[1]) if h[0]!=3 else '')
    if h[0]!=3: break
    U=ch(0,T); assert tO(U)<tO(T) and InS(U)<=InS(T) and tg(U)<=tg(T); T=U
