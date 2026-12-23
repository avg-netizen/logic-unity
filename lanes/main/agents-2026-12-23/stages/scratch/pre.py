import re,gen
def names(piece):
    if piece.startswith('variable '):
        b=piece[9:]; g=re.match(r'^[({⦃\[]([^:]*):',b)
        if b.startswith('['): return None
        return g.group(1).split() if g else None
    g=re.search(r'local (?:notation|infix\w*|prefix|postfix)[^"]*"([^"]*)"',piece)
    if g: return [g.group(1).strip()]
    if piece.startswith('include '): return []   # keep
    return None
def toks(s): return set(re.findall(r"[«»\w.'₀-₉ᵢ]+|\S",s))|set(re.findall(r"[^\W\d_][\w'₀-₉]*",s))
def prefilter(spec,ct={}):
    out={}
    for s in gen.parse(spec)[1]:
        if s[0]!='thm': continue
        k,st,ctx,full,imp=gen.find(s[1],s[2]); P=ct.get(s[3]) or gen.split(ctx)
        need=toks(st)
        for p in P:
            if p.startswith('include '): need|=toks(p[8:])
        ch=True
        keep=[False]*len(P)
        while ch:
            ch=False
            for i,p in enumerate(P):
                if keep[i]: continue
                n=names(p)
                if n is None:
                    if p.startswith('variable ['):
                        t=toks(p[9:]); vs={v for q in P if q.startswith('variable ') and names(q) for v in names(q)}
                        if (t&vs) and not (t&vs)<=need: continue
                        ok=True
                    else: ok=True
                elif n==[]: ok=True
                else: ok=any(x in need for x in n)
                if ok:
                    keep[i]=True; ch=True
                    if not p.startswith('open'): need|=toks(re.sub(r'"[^"]*"','',p))
        out[s[3]]=[p for p,x in zip(P,keep) if x]
    return out
if __name__=='__main__':
    import sys
    for x in sys.argv[1:]:
        a=prefilter(x+'.txt'); full={s[3]:len(gen.split(gen.find(s[1],s[2])[2])) for s in gen.parse(x+'.txt')[1] if s[0]=='thm'}
        print(x,sum(full.values()),sum(map(len,a.values())),max(full.values()),max(map(len,a.values())))
