"""loops on integers for proveorder.py. A file of loops/ says
    from loopdsl import loop; VARS,step,elements,order = loop('x:Z y:N', ['x>0 : x=x+y, y=y-1', ...], RANK)
Every entry is one possible step: conditions separated by commas, then a colon, then simultaneous assignments; '?' = any value, 'any E' = any value with condition E on NAME_ (new value).
N: a natural number; an assigned negative value becomes 0. Allowed if all negative values behave like 0 (usually: the loop ends). Z: an integer, kept as p - q with p = 0 or q = 0."""
import re
import proveorder as P
def split(s): return [x.strip() for x in re.split(r',(?![^()]*\))',s) if x.strip()]
def loop(vars,branches,rank=None):
    """rank: optional formula, a list of 'conditions : c2, c1, c0' for the value w^2*c2 + w*c1 + c0; no condition true = 0; the conditions must exclude each other"""
    names=[]; kind=[]
    for v in vars.split(): a,b=v.split(':'); names.append(a); kind.append(b)
    n=sum(1 if k=='N' else 2 for k in kind)
    def env(xs):
        out={}; pos=[]; i=0
        for a,k in zip(names,kind):
            if k=='N': out[a]=xs[i]; i+=1
            else: out[a]=xs[i]-xs[i+1]; pos.append((xs[i],xs[i+1])); i+=2
        return out,pos
    def conj(fs):
        r=None
        for f in fs: r=f if r is None else r&f
        return r
    def step(*xs):
        x,_=env(xs[:n]); y,pos=env(xs[n:]); one=xs[0]*0; tot=None; k=dict(zip(names,kind))
        for b in branches:
            g,u=b.split(':',1); e={**x,**{a+'_':y[a] for a in names},'mod':lambda t,m,r:P.mod(t+one,m,r)}
            fs=[eval(c,{},e) for c in split(g)]; done=set()
            for c in split(u):
                m=re.match(r'(\w+)=(?!=)(.*)',c)
                if not m: fs.append(eval(c,{},e)); continue          # a condition on new values NAME_
                a,t=m.group(1),m.group(2).strip(); done.add(a)
                if t=='?': continue
                v=eval(t,{},e)+one; f=y[a]==v
                if k[a]=='N' and not (all(z>=0 for z in v.c) and v.k>=0): f=f|((v<0)&(y[a]==0))
                fs.append(f)
            fs+=[y[a]==x[a] for a in names if a not in done]
            r=conj(fs); tot=r if tot is None else tot|r
        return conj([tot]+[(p==0)|(q==0) for p,q in pos])
    def elements(*xs):
        _,pos=env(xs); return conj([(p==0)|(q==0) for p,q in pos]) if pos else xs[0]>=0
    def order(*xs):
        """value of x <= value of y"""
        one=xs[0]*0; val=[]; yes=one==0
        for z in (xs[:n],xs[n:]):
            e={**env(z)[0],'mod':lambda t,m,r:P.mod(t+one,m,r)}; ps=[]; rest=yes
            for r in rank:
                c,v=r.split(':'); c=conj([eval(t,{},e) for t in split(c)] or [yes]); ps.append((c,[eval(t,{},e)+one for t in split(v)])); rest=rest&~c
            m=max(len(v) for _,v in ps); val.append([(c,[one]*(m-len(v))+v) for c,v in ps]+[(rest,[one]*m)])
        tot=None
        for c,u in val[0]:
            for d,v in val[1]:
                le=u[-1]<=v[-1]
                for a,b in list(zip(u,v))[-2::-1]: le=(a<b)|((a==b)&le)
                f=c&d&le; tot=f if tot is None else tot|f
        return tot
    order.values=True                                      # an order given by values below w^3: total, transitive, no infinite descent
    return n,step,elements,(order if rank else None)
