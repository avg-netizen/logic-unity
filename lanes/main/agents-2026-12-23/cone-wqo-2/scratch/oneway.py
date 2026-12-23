# one-way maps (LiftEmb) between tapes given by shapes: search with backtracking
import sys,re,time
def parse(s):
    r=[None]
    for i,w in enumerate(s.split(),1):
        c=w[0]; a=[int(x) for x in re.findall(r'\d+',w)]
        r.append((c,a))
    return r
def info(g):
    n=len(g)-1; pt=[0]*(n+1); lv={}; k=[None]*(n+1)
    def lvl(t):
        y=g[t][1][0]; return lvl(g[y][1][0])+1 if g[y][0]=='S' else 1
    for i in range(1,n+1):
        c,a=g[i]
        pt[i]={'B':i-1,'V':i-1,'R':2}.get(c, a[-1] if a else 0)
        k[i]={'B':(0,0),'R':(0,0),'N':(0,1),'K':(1,0),'F':(1,0),'V':(2,0)}.get(c) or (0,lvl(a[0])+1)
    return n,pt,k
def emb(P,Q,exact=False):
    n,p,k=P; m,q,h=Q
    # reach[a] for x: walk up from x
    f=[0]*(n+1); f[2]=2
    sys.setrecursionlimit(10000)
    def ok(i,x):
        if (h[x]!=k[i]) if exact else (h[x]<k[i]): return False
        t=f[p[i]]; y=q[x]
        while y>t:
            if y<3 or h[y]<k[i]: return False
            y=q[y]
        return y==t
    def go(i):
        if i>n: return True
        for x in range(f[i-1]+1,m-(n-i)+1):
            if ok(i,x):
                f[i]=x
                if go(i+1): return True
        return False
    return n<=m and go(3)
def U(k):
    r=['B','B','R','N3','K4']; t=5; b=k+1
    while b>0:
        for j in range(b-1): r.append(f'F{t}'); r.append(f'K{len(r)}')
        r.append(f'F{t}'); n=len(r); r.append(f'S{t},{n}'); last=r[-1]; r.append(f'K{n+1}'); t=n+2; b-=1
    r.pop(); r.append(last); return ' '.join(r)
if __name__=='__main__':
    us=[U(k) for k in range(5)]
    for u in us[:3]: print(u)
    I=[info(parse(u)) for u in us]
    print('lift',[[int(emb(a,b)) for b in I] for a in I]); print('exact',[[int(emb(a,b,True)) for b in I] for a in I])
    ts=[l for l in open(sys.argv[1]) if l.startswith('B')]; J=[info(parse(t)) for t in ts]  # decreasing rank
    t0=time.time(); good=bad=ex=0
    for i in range(len(J)):
        for j in range(len(J)):
            if i==j: continue
            if emb(J[i],J[j]):
                if i>j: good+=1
                else: bad+=1; print('BAD',ts[i],ts[j]) if bad<4 else None
                if emb(J[i],J[j],True): ex+=1
    print(len(J),'tapes; LiftEmb pairs',good,'bad',bad,'of these NestEmb',ex,'sec',round(time.time()-t0))
