"""Common suffix-functionals, using several radix shapes and verified rewrite paths."""
import argparse
from collections import defaultdict
from pathlib import Path
import json
import sys
from flow_probe import solve, bits, NAMES
from rewriting import RULES, T, value

def shape_digits(shape,offset):
    chars=[]
    for b in reversed(shape):
        offset,d=divmod(offset,b)
        chars.append('ft'[d] if b==2 else str(d))
    return ''.join(reversed(chars))

def suffixes(cap,ternaries):
    words=[]
    for n in range(ternaries+1):
        k=0
        while 2**k*3**n<=cap:
            slope=2**k*3**n
            shape=[3]*n+[2]*k
            words.extend(shape_digits(shape,v) for v in range(slope))
            k+=1
    return words

def path_between(source,target):
    n=value(source); m=value(target)
    orbit=[n]
    while orbit[-1]!=m:
        if orbit[-1]==1 or len(orbit)>2000: return None
        orbit.append(T(orbit[-1]))
    if source==target: return []
    fwd=[]; rev=[]
    def step(w,i,j,reverse=False):
        a,b=RULES[i]
        if reverse: a,b=b,a
        assert w[j:j+len(a)]==a
        (rev if reverse else fwd).append((NAMES[i],j))
        return w[:j]+b+w[j+len(a):]
    # Direct halving with a still-mixed prefix.
    if n>=m and source.rstrip('>')==target[:-1]+'f'*(len(orbit)-1):
        return [(NAMES[0],len(source)-2-i) for i in range(len(orbit)-1)]
    w=target
    i=len(orbit)-1
    while any(c in '012' for c in w):
        if not i: break
        i-=1
        if orbit[i]%2==0:
            w=step(w,0,len(w)-1,True)
            continue
        j=max(j for j,c in enumerate(w) if c in '012')
        while j<len(w)-2:
            ix=next(k for k in range(2,8) if RULES[k][1]==w[j:j+2])
            w=step(w,ix,j,True)
            j+=1
        w=step(w,1,j,True)
    def normalize(q,goal):
        while q!=goal:
            for ix in range(2,11):
                j=q.find(RULES[ix][0])
                if j>=0:
                    q=step(q,ix,j);break
            else: break
        return q
    q=source
    for h in range(i):
        q=normalize(q,'')
        q=step(q,orbit[h]%2,len(q)-2)
    if q!=w:
        source3=[i for i,c in enumerate(q) if c in '012']
        target3=[i for i,c in enumerate(w) if c in '012']
        removed=len(source3)-len(target3)
        if removed<0: return None
        if removed:
            # Normalize the prefix ending at the last ternary digit to be removed.
            bound=source3[removed-1]+1
            while True:
                for ix in range(2,11):
                    j=q.find(RULES[ix][0],0,bound)
                    if j>=0:
                        q=step(q,ix,j)
                        bound+=len(RULES[ix][1])-len(RULES[ix][0])
                        break
                else:break
        for h,pos in enumerate(target3):
            j=[i for i,c in enumerate(q) if c in '012'][h]
            if j<pos:return None
            while j>pos:
                ix=next((k for k in range(2,8) if q[j-1:j+1]==RULES[k][0]),None)
                if ix is None:return None
                q=step(q,ix,j-1);j-=1
        if q!=w:return None
    return fwd+rev[::-1]

def edges_for(prefix,words,depth,extra):
    indexed=defaultdict(list)
    for i,w in enumerate(words,1):
        indexed[value('<'+prefix+w+'>')].append(i)
    ternary_count=[0]+[sum(c in '012' for c in prefix+w) for w in words]
    candidates=[]
    for x,ids in indexed.items():
        y=x; odd=0; emitted=0
        for k in range(1000):
            if k and y in indexed:
                targets=[b for b in indexed[y] if odd>=ternary_count[b]]
                if targets:
                    for a in ids:
                        candidates.extend((a,b) for b in targets)
                    emitted+=1
                    if emitted>=depth:break
            if y==1: break
            odd+=y%2;y=T(y)
    # Direct stripping and equal-value normalization can give extra edges.
    if extra:
        lookup={w:i for i,w in enumerate(words,1)}
        for i,w in enumerate(words,1):
            if w.endswith('f') and w[:-1] in lookup:
                candidates.append((i,lookup[w[:-1]]))
            y=value('<'+prefix+w+'>')
            for j in indexed[y]:
                if i!=j and path_between('<'+prefix+w+'>','<'+prefix+words[j-1]+'>') is not None:
                    candidates.append((i,j))
    return list(dict.fromkeys(candidates))

def run(args):
    ps=['' if s=='_' else s for s in args.prefixes]
    words=suffixes(args.cap,args.ternaries)
    forests=[edges_for(p,words,args.depth,True) for p in ps]
    print('prefixes',ps,'suffixes',len(words),'edges',list(map(len,forests)),flush=True)
    out={}
    for mask in args.masks or range(1,2**(len(ps)-1)):
        sol=solve(ps,forests,mask,len(words))
        if sol is None: print(mask,'no support',flush=True);continue
        result=[]
        for p,edges in zip(ps,sol):
            runs=[];rules=set()
            for a,b,w in edges:
                u,v=[words[c-1] for c in (a,b)]
                path=path_between('<'+p+u+'>','<'+p+v+'>')
                assert path is not None,(p,u,v)
                rules.update(r for r,_ in path)
                runs.append([u,v,w])
            result.append(runs)
            if len(rules)!=11: print('missing',mask,p,set(NAMES)-rules,flush=True)
        out[mask]=result
        print(mask,'verified edges',list(map(len,result)),flush=True)
    if args.output:
        dest=Path(__file__).resolve().parent/args.output
        dest.write_text(json.dumps({'prefixes':ps,'masks':out},indent=1)+'\n')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('prefixes',nargs='+')
    ap.add_argument('--cap',type=int,default=64)
    ap.add_argument('--ternaries',type=int,default=3)
    ap.add_argument('--depth',type=int,default=2)
    ap.add_argument('--masks',nargs='+',type=int)
    ap.add_argument('--output')
    run(ap.parse_args())
