# rows.py: the bound sb_RR on recognized tapes, with the parser of paper-read (programmed from the paper text, not from Lean)
import sys,random,collections
sys.path.insert(0,'../../paper-read/scratch'); from defs import *
rnd=random.Random(24)
def rp(d):
    r=rnd.random()
    if d==0 or r<.2: return S
    if r<.4: return R(rp(d-1))
    K=[rp(d-1) for _ in range(rnd.choice([0,1,1,2]))]; n=rnd.randint(0,4)
    return M(rp(d-1),rp(d-1),K,[rnd.randint(0,len(K)+k-1) if len(K)+k else 0 for k in range(n)])
def good(U): return all(len(x)<=6 and m<=3 and all(e<=n+5 for e in x) for n,(x,m) in enumerate(U[3:]))
seen=set(); tight=collections.Counter(); rows=0; top=0; non=0; lens=collections.Counter()
while len(seen)<int(sys.argv[1]):
    p=rp(rnd.randint(1,4))
    if not legal(p): continue
    U=Stem+RR(0,p)
    if len(U)>400 or U in seen: continue
    seen.add(U)
    if len(U)<=160:
        q=parse(U); assert q is not None and legal(q) and Stem+RR(0,q)==U,p; lens['parsed']+=1; non+=canon(q)!=q
    assert good(U),(p,U)
    for n,(x,m) in enumerate(U[3:]):
        rows+=1; tight[n+5-max(x)]+=1; lens['six']+=len(x)==6; lens['m=3']+=m==3
    top=max(top,len(U))
# levels k > 0 as in sb_RR
lev=0
for _ in range(3000):
    p=rp(3)
    if not legal(p): continue
    k=rnd.randint(1,4); V=RR(k,p)
    if len(V)>400: continue
    assert good(((),)*3+V) if False else all(len(x)<=6 and m<=3 and max(x)<=n+5 for n,(x,m) in enumerate(V)); lev+=1
print(len(seen),'different tapes, longest',top,'rows;',lens['parsed'],'also parsed back, of these not canonical',non,'; rows',rows,'; other levels',lev)
print('n + 5 - greatest entry:',sorted(tight.items())[:8],'; rows with six entries',lens['six'],'; with second component 3',lens['m=3'])
# counted from the start of the whole tape: greatest entry - row number
print('whole tape: greatest entry minus row number at most',max(max(x)-n for U in seen for n,(x,m) in enumerate(U)))
# accepted tapes after one random change: does the parser still accept, and does the bound hold
acc=0;tr=0;L=[U for U in seen if len(U)<=70]
for _ in range(int(sys.argv[2])):
    U=[[list(x),m] for x,m in rnd.choice(L)]; i=rnd.randrange(3,len(U)); r=rnd.randrange(4)
    if r==0: U[i][0][rnd.randrange(len(U[i][0]))]+=rnd.choice([-1,1,2])
    elif r==1: del U[i]
    elif r==2: U.insert(i,[list(U[i][0]),U[i][1]])
    else: U=U[:i]
    U=tuple((tuple(x),m) for x,m in U); tr+=1
    if parse(U) is not None: acc+=1; assert good(U),U
print('changed tapes',tr,'accepted',acc,': bound holds')
