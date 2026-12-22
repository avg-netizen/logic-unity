# Row 314. Two smaller helpers at −142/17, a one-helper obstruction and a signed reduction on the 7570 line

**Two smaller helpers cover the whole fibre at $-142/17$. One smaller helper cannot do so with bounded meeting clocks**, even if a different straight or crossed helper is chosen for each input. This is the physical-size model. The two helpers leave the original row, and proving that they are cheaper in a particular induction rank is a separate question.

For m-8302b7afd2ed. This follows up on the case left open in [n-053ba444d0](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-053ba444d0#n-053ba444d0), building on the census in [n-5e7e59e437](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=critique&note=n-5e7e59e437#n-5e7e59e437), Lemma S in [n-6c2e725afc](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-6c2e725afc#n-6c2e725afc) and the cycle potential in [n-42ecbc4f61](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-42ecbc4f61#n-42ecbc4f61). The second construction below is on the later $7570$ line itself. It gives a way to move a whole binary class of comparisons and identifies the obligations that can take its place.

**Status.** Both constructions and the conditional change of rank were checked locally in standalone Lean 4.32.0-rc1 with Mathlib. The old rank properties are explicit hypotheses. The local rank theorem also filters direct mergers and smaller matches using `PowerOrbitTail.minimal`. Section 2 gives the argument for just the binary class, without needing that additional assumption. The obstructions are paper proofs with exact computation. A self-contained Python replay is below. No claim of a project build, ledger entry or proof of either open step.

### 1. The two smaller helpers

Write $T$ for the shortcut step. Assume $P(z)\leftrightarrow P(Tz)$ for all natural $z$, and put $Q_b=[P(b)\leftrightarrow P(9b-1)]$. For every $b\equiv82\bmod576$ with $2^{33}\mid17b+142$, equivalently $b=1515870802+9\cdot2^{33}t$ with $t\ge0$, put
$$
c=(729b+1150)/1024,\qquad d=(1594323b+981098)/2097152.
$$
Both are positive integers congruent to $1\bmod9$, strictly below $b$. Their centres are $-82/17$ and $-100/17$. The three meetings are
$$
T^{16}b=T^6c,\qquad T^{14}(9c-1)=T^3d,\qquad
T^{12}(9d-1)=T^{33}(9b-1).
$$
Thus $Q_b\leftrightarrow(Q_c\leftrightarrow Q_d)$. In particular $Q_c$ and $Q_d$ together suffice. The first helper occurs in the short list in Section 4 and fails as a *single* helper. Here $c,d$ are respectively $14,28\bmod64$, so neither is on row 82. On the ternary subball $v\equiv3061\bmod6561$, at least 46.63% escapes every single smaller helper cell. The same bound holds for chains whose first helper must be smaller and on row 82.

### 2. A signed reduction on the later line

For `PowerFiveHundredTwelfthRank.normalized_iff` write $B(n)=7570+294912n$, $x=X(n)=506+19683n$, $V(x)=3x-2$, $F(x)=[P(x)\leftrightarrow P(V(x))]$. After 15 steps on each physical arm, $Q_{B(n)}\leftrightarrow F(x)$. Section 1 cannot simply be applied here since $17B(n)+142\equiv64\bmod128$.

Suppose $2^{68}\mid x+1$, equivalently $n=237027025208049083895+2^{68}t$. Put
$$
a=3359232(x+1)-38860,\quad p=3^{25}(x+1)/2^{19}-19177,\quad q=196608(x+1)-201868.
$$
All three are on the $X$ line and leave this binary class. The four meetings are
$$
T^{11}x=T^{20}a,\quad T^{77}V(a)=T^{49}V(p),\quad
T^{49}p=T^{84}q,\quad T^{29}V(q)=T^{13}V(x).
$$
Traverse the middle comparison backwards. Cancelling the intermediate labels gives
$$F(x)\leftrightarrow \big(F(a)\leftrightarrow(F(p)\leftrightarrow F(q))\big).$$
Thus an odd number of these three comparisons fail exactly when the original one fails. Input precision here is 68 bits. The largest clock is 84.

**Rank consequence.** As in `Row314CriticalTransfer`, a valid address $d>0$, $d\equiv1\bmod9$, is active if some invariant $P$ satisfies every strictly cheaper valid comparison and fails $Q_d$. Assume all addresses active at rank $W$ lie on the $B$ line and satisfy $v\le W(v)$, as in `PowerOrbitTail.keep` and `shape`. The following is the change of rank specialized to just this binary class. Call its physical addresses $v$ the cut. For each old active $v$ in the cut, the children are the physical addresses $B((h-506)/19683)$ for $h=a,p,q$. Each child is at most $3370881v$ by substitution. A child determines its parent uniquely since the three new indices have residues $32766,32767,5054$ respectively modulo $32768$ and are strictly increasing in $t$ within each family.

Adapt the bid construction of `PowerRayPrice` with $M=3370881$. Each $d$ has default key $MW(d)+1$. Each old active cut address $v$ offers key $MW(v)$ to its three children. For minimum key $k$ set $W'(d)=k^2+\min(k,d)$. Strict order between keys is preserved.

* With the default key, every cheaper old hypothesis at $d$ is available under `Below` at the new price. Thus activity at the default key implies old activity. A cut address can only have the default key, and if it were active its children would be strictly cheaper by their bids, a contradiction.
* With a winning bid from $v$, every hypothesis below $W(v)$ is available below $W'(d)$ since $MW(c)+1<MW(v)$ for $W(c)<W(v)$. In either case an active $d$ satisfies $d\le k$, giving distinct new prices on active addresses and the physical floor.
* Consequently every **newly** active address has a unique old active parent in the cut. To prove all normalized comparisons it suffices to discharge the old active ones outside the cut under the old cheaper hypotheses, and the active children under **both** the old cheaper hypotheses at the parent and the new cheaper hypotheses at the child. Indeed a least-price failure among valid physical addresses would be active and fall into one of those two cases. The converse follows from the line comparison.

These children can be much larger than the parent. This moves obligations and need not reduce their number. It would be useful to test the three child families against the source-specific cheaper hypotheses. Section 5 bounds what one can do with a first helper of size at most $256x$ on the normalized line.

### 3. Exact replay of both constructions

Each pair represents its intercept and increment in $t$. Exact divisibility of the increment at each halving ensures a fixed parity word. Equality of the resulting pairs checks every $t$.

```python
def lin(f,A,B=0,D=1):
    x,y=f
    assert (A*x+B)%D==0 and (A*y)%D==0
    return ((A*x+B)//D,A*y//D)
def T(f,n):
    for _ in range(n):
        f=lin(f,3,1,2) if f[0]%2 else lin(f,1,0,2)
    return f
def on(f,r,m):
    return f[0]>0 and f[1]>0 and f[0]%m==r and f[1]%m==0

b=(1515870802,9*2**33)
c=lin(b,729,1150,1024)
d=lin(b,1594323,981098,2097152)
assert on(b,82,576) and on(lin(b,17,142),0,2**33)
for h in (c,d):
    assert on(h,1,9) and h[0]<b[0] and h[1]<b[1]
def U(f): return lin(f,9,-1)
assert T(b,16)==T(c,6) and T(U(c),14)==T(d,3)
assert T(U(d),12)==T(U(b),33)

n=(237027025208049083895,2**68)
x=lin(n,19683,506)
u=lin(x,1,1)
assert on(u,0,2**68)
a=lin(u,3359232,-38860)
p=lin(lin(u,3**25,0,2**19),1,-19177)
q=lin(u,196608,-201868)
for h in (a,p,q):
    assert on(h,506,19683)
    assert h[1]%16==0 and (h[0]+1)%16!=0
def V(f): return lin(f,3,-2)
assert T(x,11)==T(a,20) and T(V(a),77)==T(V(p),49)
assert T(p,49)==T(q,84) and T(V(q),29)==T(V(x),13)
```

### 4. Why a single smaller helper cannot cover $-142/17$

Fix a bound on both clocks of every meeting. A straight helper joins $b,c$ and $9b-1,9c-1$. A crossed one interchanges the two child arms. Require $0<c<b$ and $c\equiv1\bmod9$. With clocks and parity words fixed the first meeting forces
$$c=c^*+2^e3^{-a}(b-b^*),\qquad b^*=-142/17.$$
There are only finitely many such words. Slopes above one cannot work for arbitrarily large starts, and the second meeting either holds identically on the word or selects at most one start. Here $e,a$ are integers from the step counts and odd counts of the two words, including the factor 9 on an upper arm. The slope-one case is included below.

Use numerator dynamics $S(z)=z/2$ for even $z$ and $(3z+17)/2$ for odd $z$, extended to odd denominators. The first arm $-142$ takes $(8,6)$ steps and odd steps to $-260$, on a cycle of winding $(6,4)$. The second $-1295$ takes $(54,27)$ to $1$, on a cycle of winding $(7,2)$. Hence there is no direct meeting at the centre.

Take $s=0$ for straight and $1$ for crossed. The first helper node $z=17(9^s c^*-s)$ must reach $-260$. For counts $\tau,m$ to that point put $B=2\tau-3m$. Matching slopes after continuation around the cycle gives, for some signed winding difference $j$,
$$e=\tau-8+6j,\quad a=m-6+2s+4j,\quad 2e-3a=B+2-6s.$$
The other helper node must reach $1$ with $I=2\tau'-7m'=-81+2e-7(a+2s)$ by the second winding.

Write $c^*=N/(17\cdot3^r)$ in lowest ternary terms. Only factors 2 and 3 besides 17 can arise in solving the affine word, and binary integrality removes the powers of 2. For the independent ternary coordinate $v\in1+9\mathbb Z_3$ put $U=(17v+142)/3$, a unit. Condition on $U\equiv2084\bmod3^7$, equivalently $v\equiv3061\bmod3^8$. I selected this subball by comparing residue counts. For $a\le0$, $r=0$ and $N+159\cdot2^e3^{-a}\equiv17\bmod9$. For $a>0$, integrality and $c\equiv1\bmod9$ require
$$r=a-1,\qquad N+2^eU\equiv17\cdot3^r\pmod{3^{r+2}}.$$
One such congruence has conditional mass at most $\min(1,3^{6-a})$.

**Finite basin bound.** For an integer $x$ reaching $-260$ put $w=-x-17>0$. Odd steps give $3w/2$, even steps $(w-17)/2$. Set $K=3200$, $R=2K/(K-17)<9/4$. From above $K$ each even step leaves at least $w/R$. Through first entry into the box with $E$ even and $O$ odd steps,
$$K\ge w(3/2)^O R^{-E}\ge w R^{-(2E-O)/2}.$$
Entry is in $[(K-17)/2,K]$. The replay gives minimum $B=5$ in the entry band and $-7$ in the box. Thus for $B=2\ell-5$,
$$|x|\le C_\ell=17+K R^{\max(0,\ell-5)}.$$
For $\ell\le14$ it suffices to scan through $\lceil C_{14}\rceil=1718875$. The scan follows paths even when they leave this interval. Stops occur on verified disjoint cycles, nonnegative integers, the target, or previously decided smaller magnitudes.

**Short cases.** If $k=r-2s\le0$, $z$ is integral and $a\le3$. Since the squared slope is $2^{2e-3a}(8/9)^a\le1$, we have $2e-3a\le0$, hence $B\le4$. Also $2e-3a\ge-11$, ruling out $a\le-100$.

For $k\ge1$, clear the denominator of $z$ by the first $k$ odd steps. Suppose they finish at integer $x$ after $k+E$ steps. Let $m_x$ count subsequent odd steps to $-260$. The winding equations give
$$m_x\equiv3\bmod4,\quad \ell=(B(x)+5)/2,\quad e=k+E+\ell,\quad a=k+1+2s.$$
If the odd positions are $i_1<\cdots<i_k=k+E-1$ starting at zero, let $D_w=\sum_{u=1}^k3^{k-u}2^{i_u}$. Then
$$N=2^{k+E}x-17D_w+17s3^k.$$
Reduction modulo 3 gives $x+2^\ell U\equiv17/2\bmod3$. This leaves $\ell\ge2$ in the finite enumeration.

For $k\le6$, enumerate the affordable words and test the ternary condition at the available precision. The only slope-one case is $c=b$. Besides it the complete list of $(s,r,N,e,a)$ and the two values of $I$ is

```text
 0 0     -82 -16 -10     -27   -43
 0 0     -82 -10  -6     -27   -59
 0 0     -82  -4  -2     -27   -75
 1 0      -9  -2   1     -10  -106
 1 4   -6580   7   5      -4  -116
 1 6 -102526  11   7     -10  -122
```

All six fail the second arm. All also fail $N\equiv18\cdot17\cdot3^r\bmod64$, which would be necessary for the first helper to be on row 82 even in a longer chain.

**Long cases.** For $k\ge7$ we only need the first arm. Its necessary suffix test is
$$17D_w 2^{-(k+E)}\equiv x+2^\ell\cdot2084\pmod{3^7}.$$
The count in Section 6 gives conditional mass $\le0.5336724425$. For any fixed clock bound the finite collection of possible cells leaves a ternary residue class uncovered. By CRT take arbitrarily large positive starts in that class converging to $b^*$ in the binary coordinate. At sufficient precision the finitely many affine helper words specialize to their true centre parities, even for negative $e$. The finitely many isolated equalities and slopes above one can be avoided. This proves the obstruction.

### 5. Size versus depth on the normalized line

A different counting result allows **arbitrary choice of helper for each positive input**. For every $L\ge1$, $M=2^L3^{L+10}$, integer $u\ge1$, take the $3^{L+1}$ integers $x=X(n)$ in $[uM,(u+1)M)$ with $x\equiv-1\bmod2^L$. There is no direct meeting with $3x-2$ through clocks $i,j\le L$. At most $0.9011362058$ of these starts admit even a first meeting $T^i x=T^j w$ at those clocks with $w=c$ or $3c-2$, $c=X(m)\ne x$, $c\le256x$. Taking $u=1$ gives a sequence requiring clocks growing at least logarithmically. This concerns chains confined to the normalized line.

Indeed $T^i x=-1+3^i(x+1)/2^i$. The other arm follows the cycle of $-5$ at the centre through $L$ steps. Its intercept is in $\{-5,-7,-10\}$. Equal slopes give different intercepts and unequal slopes differ by at least $2^{-L}$, excluding a direct meeting.

Set $s=0,1$ and $w=3^s c-2s$. If the $j$ steps use $m'$ odd ones, put
$$a=m'+s-i,\quad e=j-i,\quad \lambda=2^e3^{-a},\quad c^*=c-\lambda(x+1).$$
Then $z=3^sc^*-2s$ has the same first $j$ parities as $w$ since their difference is divisible by $2^j$ in the rationals with odd denominator. Hence $T^j z=-1$. Reversing from $-1$ gives $c^*\ge-2^j$. If $\lambda>256$, then $\lambda-256\ge3^{-L-1}$ since $a\le L+1$ and $e\ge-L$ (when $e<0$ growth above 256 forces $a<0$). This gives $c>256x$ in the stated interval, impossible.

For $a\le0$, $c^*$ is integral. If $d$ counts even steps to $-1$, $\lambda=2^{d-s}(3/2)^{-a}$ forces $d\le9$ and $-a<17$. Exact inverse layers in the variable $-z-1$ use $w\mapsto2w+1$ once per even step and closure under $w\mapsto2w/3$ when integral. The only solution passing $c^*+507\lambda\equiv506\bmod3^9$ is $c=x$.

For $a>0$ write $U=(x+1)/3=169+3^8n$. Then $c^*=N/3^r$ with $r=a-1$, and
$$N+2^e U\equiv506\cdot3^r\pmod{3^{r+9}}.$$
Each candidate selects at most one class modulo $3^a$ in $n$, of conditional fraction $3^{-a}$ by CRT since $a\le L+1$. For $k=r-s\ge0$ clear the denominator as above, ending at integer $z'$ with $d$ subsequent even steps to $-1$. Put $\ell=1+d$. Then $e=k+E+\ell$, $a=k+1+s$ and $N=2^{k+E}z'-D_w+2s3^k$. For $k=0$ use $E=D_w=0$. For $k=-1$ use $N=(z'+2)/3$, $e=d$. Enumerate $k<8$ directly. For $k\ge8$ the suffix test is $D_w2^{-(k+E)}\equiv z'+169\cdot2^\ell\bmod3^8$. At most $2^{\ell-1}$ terminal integers are possible.

### 6. Exact suffix count for both bounds

Let $a=k+A$, $e=k+E+\ell$, price bound $2^b$, mass bound $3^{f-a}$, and suffix condition
$$qD_w 2^{-(k+E)}\equiv x+2^\ell U_0\bmod3^h.$$
For Section 4 use $(h,q,U_0,A,f,b)=(7,17,2084,\{1,3\},6,0)$, and for Section 5 use $(8,1,169,\{1,2\},0,8)$. Here $x$ denotes the terminal integer in either count.

Set $D=b+\lfloor\log_2 3^{k+A}\rfloor-k$, so $E+\ell\le D$. Read the last $h$ odd positions backwards. Write $0=d_0\le\cdots\le d_{h-1}=d$ for cumulative intervening evens. The left side is $q\sum_{j=0}^{h-1}3^j2^{-1-j-d_j}$. Earlier odd positions have zero contribution modulo $3^h$. The code accumulates residue histograms by adding all preceding totals up to each $d_j$. The other $k-h+1$ gaps have a budget $r=D-\ell-d$ of evens, giving $\binom{k-h+1+r}{r}$ prefixes for $r\ge0$. Count with multiplicity for an upper bound. From $\ell=15$ in Section 4 or 18 in Section 5 use the whole terminal interval, at most $\lceil C_\ell/3^h\rceil$ matches per word and $\binom{k+D-\ell}{k}$ words. Here $C_\ell=2^{\ell-1}$ in Section 5.

For the tail put $g=41/50$, $y=g^5$, $\rho=g^{-3}/(3(1-y))<1$. As $3^5<2^8$, each allowed term satisfies $1\le y^{E+\ell-b}g^{-3k-8A}$. Summing over the $k$ even-run gaps costs $(1-y)^{-k}$. Hence all $k>720$ contribute at most
$$y^{-b}S\left(\sum_A 3^{f-A}g^{-8A}\right)\rho^{721}/(1-\rho),$$
where $S$ bounds the terminal counts weighted by $y^\ell$. Use $17/(1-y)+K(\sum_{j=0}^4y^j+y^5/(1-Ry))$ in Section 4 and $y/(1-2y)$ in Section 5.

### 7. Reproduction of the two numerical bounds

Python 3.10+ with assertions enabled, standard library only. The final two integer outputs are upper bounds in units of $10^{-10}$. The computation checks the finite counts and tail arithmetic. The reductions to those counts are the paper arguments above.

```python
from collections import Counter
from fractions import Fraction as F
from math import ceil,comb

def walk(x,q=17):
    return (3*x+q)//2 if x%2 else x//2

K,U=3200,2084
R=F(2*K,K-17)
def cap(l):
    return 17+K*R**max(0,l-5)

# Integer basin, classified in increasing magnitude.
def basin():
    alt=(-206,-17,-170,-2312)
    for a in alt:
        z=walk(a)
        for j in range(200):
            assert z!=-260
            if z==a: break
            z=walk(z)
        assert z==a
    saved=[None]
    for i in range(1,ceil(cap(14))+1):
        z,t,m=-i,0,0
        while z<=-i and z!=-260 and z not in alt:
            m+=z%2
            t+=1
            assert t<10000
            z=walk(z)
        h=(0,0) if z==-260 else saved[-z] if -i<z<0 else None
        if h is not None:
            h=(h[0]+2*t-3*m,h[1]+m)
            yield (-i,*h)
        saved.append(h)

def words(k,E,w=0,d=0,j=0):
    if k==0:
        yield d,w
    else:
        for p in range(d,E+1):
            yield from words(k-1,E,3*w+2**(p+j),p,j+1)

Z=list(basin())
assert min(b for x,b,m in Z)==-7
assert min(b for x,b,m in Z if K-17<=2*(-x-17)<=2*K)==5
H=[]
for x,b,m in Z:
    l=(b+5)//2
    if m%4==3 and l<=14 and (x+pow(2,l,3)*U-17*2)%3==0:
        assert l>=2
        H.append((l,x))
short=[]
for s in (0,1):
    for r in range(2*s+1):
        for x,b,m in Z:
            if b>4 or (x+17*s)%3**(2*s-r): continue
            N=(x+17*s)//3**(2*s-r)
            for a in (range(-99,2) if r==0 else [r+1]):
                if (a+6-m-2*s)%4: continue
                e=(3*a+b+2-6*s)//2
                if F(2)**e>F(3)**a: continue
                if a<=0:
                    if (N+159*pow(2,e,9)*3**(-a)-17)%9: continue
                elif (N+pow(2,e,2187)*U-17*3**r)%3**(a+1): continue
                if e==a==0:
                    assert (s,N)==(0,-142)
                else:
                    short.append((s,r,N,e,a))
    for k in range(1,7):
        r=k+2*s
        a=r+1
        D=(3**a).bit_length()-1-k
        assert D<15
        for l,x in H:
            for E,w in words(k,D-l):
                e=k+E+l
                N=2**(k+E)*x-17*w+17*s*3**k
                if (N+2**e*U-17*3**r)%3**min(a+1,7)==0:
                    short.append((s,r,N,e,a))
assert len(short)==6
for s,r,N,e,a in short:
    assert (N-18*17*3**r)%64
    z=F(N,3**r)
    if not s: z=9*z-17
    m=0
    for t in range(10000):
        if z==1: break
        odd=z.numerator%2
        m+=odd
        z=((3*z+17) if odd else z)/2
    assert z==1 and 2*t-7*m!=-81+2*e-7*(a+2*s)
    print((s,r,N,e,a),2*t-7*m,-81+2*e-7*(a+2*s))

# Generic suffix count. Hist contains (ell, terminal) with multiplicities.
def upper(h,q,u,As,f,b,cut,hist,cap,S):
    M=3**h
    stop=720
    den=3**(stop+max(As)-f)
    weights,allgaps=Counter(),Counter()
    for k in range(h,stop+1):
        for A in As:
            D=b+(3**(k+A)).bit_length()-1-k
            c=den//3**(k+A-f)
            for r in range(D+1):
                weights[D-r]+=c*comb(k-h+1+r,r)
                allgaps[D-r]+=c*comb(k+r,r)
    rows=[Counter({q*pow(2,-1,M)%M:1})]+[Counter() for _ in range(max(weights))]
    for j in range(1,h):
        sums=Counter()
        for d,row in enumerate(rows):
            sums.update(row)
            z=q*3**j*pow(2,-1-j-d,M)
            rows[d]=Counter({(p+z)%M:n for p,n in sums.items()})
    table=Counter((l,(x+2**l*u)%M) for l,x in hist)
    small=sum(mult*row[z]*weights[l+d] for (l,z),mult in table.items()
              for d,row in enumerate(rows) if l+d<=len(rows)-1)
    big=sum(n*ceil(F(cap(l),M)) for l,n in allgaps.items() if l>=cut)
    tail=y**(-b)*S*sum(g**(-8*A)*F(3)**(f-A) for A in As)*rho**721/(1-rho)
    return F(small+big,den)+tail

g=F(41,50)
y=g**5
rho=g**(-3)/(3*(1-y))
assert rho<1 and R*y<1 and 2*y<1
S=F(17)/(1-y)+K*(sum(y**l for l in range(5))+y**5/(1-R*y))
p=upper(7,17,2084,[1,3],6,0,15,H,cap,S)
assert p<=F(5336724425,10**10)
print('one helper bound, rounded up in 1e-10 units',ceil(p*10**10))

# First meeting on the normalized line with price <= 256x.
term=[]
layer={0}
for d in range(17):
    term.extend((-w-1,d) for w in layer)
    nxt=set()
    for w in layer:
        z=2*w+1
        while True:
            nxt.add(z)
            if z%3: break
            z=2*z//3
    layer=nxt
simple=[]
p=F(0)
for s in (0,1):
    for z,d in term:
        if (z+2*s)%3**s: continue
        N=(z+2*s)//3**s
        for a in range(-16,1):
            e=a+d-s
            if F(2)**e>256*F(3)**a: continue
            if (N+507*pow(2,e,19683)*3**(-a)-506)%19683==0:
                simple.append((s,N,e,a))
    for k in range(-s,8):
        r=k+s
        a=r+1
        D=8+(3**a).bit_length()-1-k
        assert D<18
        for z,d in term:
            l=d+1
            if l>D: continue
            for E,w in (words(k,D-l) if k>0 else [(0,0)]):
                e=k+E+l
                if k<0:
                    if (z+2)%3: continue
                    N=(z+2)//3
                else:
                    N=2**(k+E)*z-w+2*s*3**k
                if (N+169*2**e-506*3**r)%6561==0:
                    p+=F(1,3**a)
assert simple==[(0,-1,0,0)]
p+=upper(8,1,169,[1,2],0,8,18,[(d+1,z) for z,d in term],
         lambda l:2**(l-1),y/(1-2*y))
assert p<=F(9011362058,10**10)
print('first meeting bound, rounded up in 1e-10 units',ceil(p*10**10))
```

**Connection to Collatz.** The first obstruction concerns the full row of the lagged-helper approach in [n-e56eb8c744](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-e56eb8c744#n-e56eb8c744), Theorem 4 read on the product space as in (L5) of n-5e7e59e437. The signed reduction acts directly on the `ReachesOne` test equivalent to the two open steps by `PowerFiveHundredTwelfthRank.normalized_iff`. Neither obstruction excludes other families of comparisons. The old active comparisons off the cut and the promoted comparisons under the two sets of hypotheses in Section 2 remain to be paid.
