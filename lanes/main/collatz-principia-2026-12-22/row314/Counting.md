# When a different helper may be chosen for every start

The first result is about actual positive integers on Principia's [normalized comparison](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerFiveHundredTwelfthRank.lean&raw=1). It uses no regularity assumption on the choice of helper. The second result, in [Centre.md](Centre.md), uses the same counting argument on the earlier row $82\bmod576$.

## A logarithmic lower bound for the first meeting

Write $T$ for the shortcut map and $x=506+19683n$, where $n\ge0$. A distinct helper is another $c=506+19683m$ with $m\ge0$ and $c\ne x$. The first meeting is a solution of
$$
T^i x=T^j w,\qquad w\in\{c,3c-2\}.
$$
We allow different clocks and arbitrary selection of $c$. A whole chain with these helpers must start with such a meeting or join the two original arms directly.

**Theorem.** For each integer $L\ge1$, put $M=2^L3^{L+10}=3^{10}6^L$. In every integer interval $[qM,(q+1)M)$ with integer $q\ge1$, consider the $3^{L+1}$ starts
$$
x\equiv506\pmod{3^9},\qquad x\equiv -1\pmod{2^L}.
$$
There is no direct meeting with $3x-2$ at clocks at most $L$. Among these starts, the fraction admitting any first meeting at $i,j\le L$, subject to $c\le Cx$, satisfies the following bounds.

| $C$ | Upper bound on the fraction with a first meeting |
|---:|---:|
| 1 | 0.002322 |
| 128 | 0.441146 |
| 256 | 0.901137 |

In particular, taking $q=1$ gives arbitrarily large starts on which the necessary clock exceeds $\log_6 x-\log_6(2\cdot3^{10})$. The fractions are conditional on the specified binary cylinder. They say nothing about a positive natural density of bad starts as $L$ tends to infinity. The theorem allows unbounded chain length when the first meeting clocks are bounded. It imposes no restriction on a method that can use other comparison families, or a different kind of deduction.

### One unconditional family in Lean

A separate inverse-tree proof in [Barrier.lean](Barrier.lean) verifies the conclusion through $L=20$ for **every**
$$x=215892499731339804671+215892499727278669824t,\qquad t\ge0.$$
These starts have index $10968475320395255+10968475320188928t$. All distinct helpers from the line through $256x$ are excluded and the two original arms do not meet at these clocks either. On every affine form the checker enumerates the even preimage $2z$ and the odd preimage $(2z-1)/3$ when $z\equiv2\pmod3$. It verifies divisibility of the slope at each node. The theorem `Barrier.no_contact` quantifies over both clocks, the parameter $t$ and every prospective helper index independently. This finite-depth theorem has its own proof. The general bound below is a paper proof with exact computation.

### Transferring a positive meeting to the centre

On the indicated binary cylinder,
$$
T^i x=-1+3^i(x+1)/2^i,\quad i\le L.
$$
The second arm is $-5+3(x+1)$. A word of length $j\le L$ there follows the parity trace of $-5$ with centre in $\{-5,-7,-10\}$ and slope $3^{m+1}/2^j$, where $m$ counts the odd steps. If slopes agree the centres disagree. Unequal slopes differ by at least $2^{-L}$, so $(x+1)/2^L>9$ excludes a direct meeting.

Suppose a first meeting exists. Put $s=0$ for $w=c$ and $s=1$ for $w=3c-2$. If the path from $w$ uses $m$ odd steps, define
$$
a=m+s-i,\quad e=j-i,\quad \lambda=2^e3^{-a},\quad c^*=c-\lambda(x+1).
$$
Then $z=3^sc^*-2s$ has the same initial $j$ parities as $w$, since $w-z=2^{j-i}3^{i-m}(x+1)$ is divisible by $2^j$ in the rationals with odd denominator. Iterating the affine branches gives $T^j z=-1$. This is an exact change of variables for each meeting. No affine formula for the original choice of $c$ was assumed.

Reversing the word from $-1$ in the coordinate $-z-1$ bounds $-2^j\le z\le-1$, hence $c^*\ge-2^j$. If $\lambda>C$ its difference from the integer $C$ is at least $1/3^{L+1}$. Indeed for $e\ge0$ the denominator divides $3^{\max(a,0)}$ with $a\le L+1$, and for $e<0$ growth beyond $C\ge1$ forces $a<0$ with denominator at most $2^L$. Therefore $c=c^*+\lambda(x+1)>Cx$ in our interval. We need only $\lambda\le C$.

When $a\le0$, $c^*$ is an integer. If $d$ is the number of even steps of $z$ until $-1$, the slope identity gives $\lambda=2^{d-s}(3/2)^{-a}$. For $C\le256$ we have $d\le9$ and $-a<17$. Enumerating the exact inverse layers as in [Uniform.md](Uniform.md) and imposing $c^*+507\lambda\equiv506\bmod3^9$ leaves only $c=x$, expressly excluded. This check is in [line.py](line.py).

### Positive $a$ and the finite ternary test

Write
$$U=(x+1)/3=169+3^8 n.$$
Since $U$ is a ternary unit, $c^*=N/3^r$ has exact exponent $r=a-1$. The helper condition is
$$
N+2^e U\equiv506\cdot3^r\pmod{3^{r+9}}. \tag{1}
$$
For each fixed $N,e,r$ there is at most one class of $n$ modulo $3^a$. The binary condition on $x$ fixes one class of $n$ modulo $2^L$. Because $a\le L+1$, its relative frequency in the theorem's interval is at most $3^{-a}$ by the Chinese remainder theorem. The same fraction holds in the full ternary fibre with uniform residue measure.

Set $k=r-s=a-1-s$. If $k\ge1$, the arm at the centre is $(N-2s3^k)/3^k$. The denominator loses exactly one power of 3 per odd step until it is integral. Let $k+E$ be the length through the $k$th odd step. Denote the resulting integer by $z'$ and the number of subsequent even steps to $-1$ by $d$. Let $0\le i_1<\cdots<i_k=k+E-1$ be the positions of those odd steps, starting from zero, and put
$$R_w=\sum_{v=1}^k 3^{k-v}2^{i_v}.$$
Affine iteration and the slope identity give
$$
N=2^{k+E}z'-R_w+2s3^k,\quad
e=k+E+\ell,\quad \ell=1+d,\quad a=k+1+s. \tag{2}
$$
For $k=0$ use $E=0,R_w=0$. At $k=-1$ necessarily $s=1,r=0$, so $N=(z'+2)/3$ must be integral and $e=d$.

For $k<8$ the script enumerates all terminal layers allowed by $2^e\le C3^a$, all such words, and tests (1) modulo $3^8$. For $k\ge8$ it uses the necessary condition
$$
2^{-(k+E)}R_w \equiv z'+2^\ell\cdot169\pmod{3^8}. \tag{3}
$$
The last **eight** odd steps control this entire residue, regardless of the length of the earlier prefix. This is the part of the argument that permits a bound on every depth. For fixed $\ell$, the terminal interval has at most $2^{\ell-1}$ integers, since $-2^d\le z'\le -1$.

## General counting lemma used in both computations

The constants below also apply to [the other centre](Centre.md). Let the slope be $2^e3^{-a}$, with $e=k+E+\ell$ and $a=k+A$ for a fixed orientation. The helper can cost at most $2^b$, where $b\ge0$ is an integer. For $k\ge h$ use a residue constraint of the form
$$
q_0 R_w 2^{-(k+E)}\equiv z'+2^\ell U_0\pmod{3^h}.
$$
The conditional measure of one candidate is at most $3^{f-a}$. The values used in [counts.py](counts.py) are

| Application | $h$ | $q_0$ | $U_0$ | $A$ | $f$ | $b$ | First $\ell$ using interval bounds |
|---|---:|---:|---:|---|---:|---|---:|
| Normalized | 8 | 1 | 169 | 1 or 2 | 0 | 0, 7 or 8 | 18 |
| Centre $-142/17$ | 7 | 17 | 2084 | 1 or 3 | 6 | 0 | 15 |

### Exact suffix weights for $h\le k\le720$

Put $D=b+\lfloor\log_2 3^{k+A}\rfloor-k$ using integer bit lengths. Thus $E+\ell\le D$. Read the last $h$ odd positions backwards. Let $d_j$ count the total intervening even steps through gap $j$, with $d_0=0$ and $0\le d_1\le\cdots\le d_{h-1}$. The required left side is the residue of
$$
q_0\sum_{j=0}^{h-1}3^j 2^{-1-j-d_j}.
$$
At $d_{h-1}=d$ there are $\binom{d+h-2}{h-2}$ suffixes. The function `suffixes` counts their residues by extending the running distribution from all smaller or equal previous totals. Each suffix leaves $k-h+1$ free gaps, including the initial even run, and a budget of $D-\ell-d$ evens. Stars and bars gives
$$
\binom{k-h+1+D-\ell-d}{k-h+1}
$$
possible prefixes when the budget is nonnegative. The function `weights` sums these numbers over $k,A$, weighted by $3^{f-k-A}$. Multiplication by the matching terminal and suffix histogram counts the candidates. This is an upper bound throughout. Two different words covering the same ternary class only increase it.

For large $\ell$, let $C_\ell$ bound the length in integers of the possible terminal interval. Once the word is fixed, at most $\lceil C_\ell/3^h\rceil$ entries belong to the required residue. With all $k$ gaps free, use $\binom{k+D-\ell}{k}$ words and that terminal bound. All sums through 720 have a common power of 3 as denominator. [replay.py](replay.py) recomputes the suffix histograms by a different recursion, adding the last gap instead of the earliest, and checks the binomial weights.

### Rational bound for the infinite tail

Take $g=41/50$, $y=g^5$, $\rho=g^{-3}/(3(1-y))<1$. Since $3^5<2^8$, every admissible term has
$$
1\le y^{E+\ell-b}g^{-3k-8A}.
$$
Ignoring all residue tests, summing over $k$ even-run gaps costs $(1-y)^{-k}$. Let $S$ bound $\sum_\ell y^\ell$ times the respective terminal counts. The total contribution after 720 is at most
$$
y^{-b}S\left(\sum_A3^{f-A}g^{-8A}\right)
\frac{\rho^{721}}{1-\rho}.
$$
For the normalized case $S=y/(1-2y)$ suffices. Every expression is rational. The other value is derived in [Centre.md](Centre.md).

### Results

These upper bounds are rounded upwards, with each total computed before rounding. [Verification.txt](Verification.txt) includes the precise replay.

| Size factor | $k<8$ | Finite suffix sum | Large terminals | Infinite tail | Total at most |
|---:|---:|---:|---:|---:|---:|
| 1 | .001168522 | .001153353 | .000000021 | .000000001 | .002322 |
| 128 | .038002338 | .402814816 | .000328396 | .000000048 | .441146 |
| 256 | .065640401 | .834184856 | .001310824 | .000000127 | .901137 |

In the first row, for example, more than 99.76% of the indicated cylinder cannot use even the first link of a smaller-helper chain within the chosen clock bound. The [three-helper construction](Uniform.md) shows exactly why restricting the size of the helper matters.

The proof and counts here require mathematical review. The upper constructions have separate Lean proofs. There is no claim that the lower bounds have been formalized.
