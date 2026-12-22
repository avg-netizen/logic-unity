# The remaining centre −142/17 on row 82

## The question and the distinction

Principia's [candidate census](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-5e7e59e437) identified three rational centres. The [crossed-helper analysis](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-6c2e725afc) gave a covering at $2906/5$. The [argument at $-14/17$](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-42ecbc4f61) used a potential on the negative cycle with minimum numerator $-206$. Its [summary](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-053ba444d0) left $-142/17$ undecided, because the bound from the first arm alone was too large. The argument below uses that potential on **a different cycle**, conditions on a ternary subball, and checks the other arm for just six possibilities.

Let $b^*=-142/17$. The binary coordinate is $18\bmod64$ and the independent ternary coordinate $v$ ranges over $1+9\mathbb Z_3$. Equivalently, finite specifications on these coordinates describe positive integers $b\equiv82\bmod576$ by the Chinese remainder theorem. Write
$$Q_b=[P(b)\leftrightarrow P(9b-1)]$$
where $P$ is any shortcut-invariant predicate.

**Result.** Under the strict physical size condition and bounded meeting clocks, one helper per input cannot cover this centre, even when the helper can vary with the input and either orientation is allowed. On the subball $v\equiv3061\bmod6561$ at least **46.6%** escapes all such one-helper cells. Two smaller helpers suffice together on the entire fibre. Thus the minimum chain length in this size model is two. With the additional restriction that the first helper must itself be on row 82 modulo 576, the same subball bound excludes chains of any length.

The two upper witnesses lie off row 82. These are size comparisons. A separate rank condition applies in [Principia's residual induction](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FRow314ResidualBuyerRank.lean&raw=1). This computation neither grants a lower rank to an off-row helper nor establishes that a point in this fibre meets the later source guards. The later $7570\bmod294912$ line has a different binary prefix. [The normalized argument](Counting.md) addresses that line directly.

## A complete two-helper cover, checked in Lean

For $b\equiv82\bmod576$ with $2^{33}\mid17b+142$, the exact progression and its helpers are

$$
\begin{aligned}
 b &= 1515870802 + 77309411328t,\\
 c &= 1079169742 + 55037657088t = (729b+1150)/1024,\\
 d &= 1152414172 + 58773123072t = (1594323b+981098)/2097152.
\end{aligned}
$$

For all natural $t$, $0<c,d<b$ and both helpers are $1\bmod9$. Three identities suffice,
$$
T^{16}b=T^6c,\qquad
T^{14}(9c-1)=T^3 d,\qquad
T^{12}(9d-1)=T^{33}(9b-1).
$$
Hence $Q_c$ and $Q_d$ together imply $Q_b$. [Chain.lean](Chain.lean) verifies the entire progression, identities and implication. It also verifies $c\equiv14$ and $d\equiv28\bmod64$, so neither is on row 82. The two slopes are $729/1024$ and $1594323/2097152$. This cover is independent of the ternary coordinate beyond $v\equiv1\bmod9$.

The construction arose from matching *both* a centre and the derivative of each arm. At $b^*$ the first helper is $-82/17$ and the second is $-100/17$. The first meeting reaches the negative cycle of $-260/17$. The last two can be found by aligning paths towards the cycle of $1/17$ and then cancelling shared terminal segments with identical reverse parities.

## Why a single helper cannot cover

A straight helper connects $b$ to $c$ and $9b-1$ to $9c-1$. A crossed helper connects $b$ to $9c-1$ and $9b-1$ to $c$. We require $c>0$, $c\equiv1\bmod9$ and $c<b$. Fixed clocks and parity words force an affine formula by solving the first meeting,
$$ c=c^*+\lambda(b-b^*),\qquad \lambda=2^e3^{-a}. $$
Only $\lambda\le1$ can serve arbitrarily large $b$. A fixed depth gives only finitely many words and clocks. A direct meeting of the original arms fails at the centre because the two cycles are distinct. A pair of affine expressions that agree only at an isolated integer can be dropped when testing for a cover of all large starts.

With numerator denominator 17 the integer map is
$$
S(x)=\begin{cases} x/2&x\text{ even},\\ (3x+17)/2&x\text{ odd}.\end{cases}
$$
The same formulas hold for rationals with odd denominator. For the first arm, $-142$ takes eight steps, six odd, to $-260$. The cycle through $-260$ has winding $(6,4)$. The other arm starts at $-1295$ and takes 54 steps, 27 odd, to $1$ on a cycle of winding $(7,2)$.

Take $s=0$ for straight and $s=1$ for crossed. In numerator coordinates the node meeting $b$ is
$$z=17(9^s c^*-s).$$
It reaches $-260$ because its orbit meets that of $-142$. Write $\tau,m$ for the steps and odd steps of $z$ to $-260$, and $B=2\tau-3m$. Matching slopes after continuing to the same cycle point gives
$$e=\tau-8+6j,\qquad a=m-6+2s+4j,\qquad
2e-3a=B+2-6s \tag{1}$$
for some integer winding difference $j$. The winding difference may be negative. At the second node, define $I=2\tau'-7m'$ using a path to $1$. A necessary condition for the other meeting is
$$I=-81+2e-7(a+2s). \tag{2}$$
For $s=1$ the second node has slope $\lambda$ against $9$ on the caller side, which accounts for the additional $2$ in (2).

### The ternary subball

The binary meeting formulas give $c^*=N/(17\cdot3^r)$ for some $r\ge0$. Indeed the only other possible denominator factor is 2 and the centre value is binary integral. On the ternary side put $U=(17v+142)/3$. This always has valuation zero. If $a\le0$, the condition $c\equiv1\bmod9$ forces $r=0$ and
$$N+159\cdot2^e3^{-a}\equiv17\pmod 9.$$
If $a>0$, the formula for $c$ forces $r=a-1$ in lowest ternary terms and
$$
N+2^e U\equiv17\cdot3^r\pmod{3^{r+2}}. \tag{3}
$$
These are the valuation restrictions of [Lemma S](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-6c2e725afc) at this centre.

Condition now on $U\equiv2084\bmod2187$, equivalently $v\equiv3061\bmod6561$. The conditional mass of (3) is at most $\min(1,3^{6-a})$. This subball was selected after comparing residue counts. The proof checks it afresh using exact arithmetic. Its binary coordinate is unchanged.

### Bounding all possible terminals

For an integer $x$ reaching $-260$, let $w=-x-17$. Such an $x$ is below $-17$ by forward invariance of $[-17,\infty)$. Odd steps of $x$ send $w$ to $3w/2$, even steps to $(w-17)/2$. Use $K=3200$, $R=2K/(K-17)<9/4$. While $w>K$ each even step gives at least $w/R$. If there are $E$ even and $O$ odd steps through the first entry into $w\le K$, then
$$K\ge w(3/2)^O R^{-E}\ge w R^{-(2E-O)/2}.$$
The final step enters $[(K-17)/2,K]$. The finite check gives band minimum $B=5$ and minimum $-7$ inside the box. Outside, the segment has $2E-O>0$. For $B=2\ell-5$ the full bound is therefore
$$|x|\le C_\ell=17+K R^{\max(0,\ell-5)}.$$

[centre.py](centre.py) computes the $-260$ basin on integers of magnitude at most $\lceil C_{14}\rceil=1718875$. It follows paths even when they leave the interval. It stops on a verified disjoint cycle, on reaching a nonnegative integer, or on a decided smaller magnitude. Timeouts raise errors. [replay.py](replay.py) independently checks all 150,500 hits and the remaining entries using a separate visitation table.

### Integral nodes and short reductions

If $k=r-2s\le0$, the node $z$ in (1) is integral. We have $a\le3$. Since $\lambda^2=2^{2e-3a}(8/9)^a\le1$, the integer $2e-3a$ is at most zero. Hence $B\le4$, which is covered by the finite basin check. Also $2e-3a\ge-11$ so $a\le-100$ is impossible, since $(8/9)^{100}<2^{-11}$. There is a single possibility with $\lambda=1$ passing the first test, the identity $c=b$. It is excluded.

For $k\ge1$, $z=(N-17s3^k)/3^k$. Use the first $k$ odd steps to clear this denominator. If these take $k+E$ steps and end at $x$, with subsequent counts $\tau',m'$ to $-260$, then (1) gives
$$
m'\equiv3\pmod4,\quad
\ell=(2\tau'-3m'+5)/2,\quad
e=k+E+\ell,\quad a=k+1+2s.
$$
The word formula is $N=2^{k+E}x-17R_w+17s3^k$ with $R_w$ as in [Counting.md](Counting.md). The mod 3 test in (3) forces $x+2^\ell U\equiv17/2\bmod3$ since the word ends in an odd step. The enumerated eligible terminals start at $\ell=2$.

For $k\le6$ we can enumerate all words within the price bound and test (3) at the available precision. Including integral nodes, the complete list after the first-arm and residue tests is below. The entries are necessary possibilities before the second arm is checked.

| $s$ | $r$ | $N$ | $e$ | $a$ | Actual $I$ | Required $I$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | −82 | −16 | −10 | −27 | −43 |
| 0 | 0 | −82 | −10 | −6 | −27 | −59 |
| 0 | 0 | −82 | −4 | −2 | −27 | −75 |
| 1 | 0 | −9 | −2 | 1 | −10 | −106 |
| 1 | 4 | −6580 | 7 | 5 | −4 | −116 |
| 1 | 6 | −102526 | 11 | 7 | −10 | −122 |

Each fails (2). Also none satisfies $N\equiv18\cdot17\cdot3^r\bmod64$, so none permits an on-row first helper even if more helpers follow. The second entry is exactly the first helper in the successful chain. It fails as a **single** helper.

### All longer words

For $k\ge7$, (3) implies
$$17R_w2^{-(k+E)}\equiv x+2^\ell\cdot2084\pmod {3^7}.$$
Apply the [general counting lemma](Counting.md) with that residue. Up through $\ell=14$ use the actual eligible terminal histograms. From 15 onwards use $C_\ell$. A bound on the infinite terminal series is
$$S=\frac{17}{1-y}+K\left(\sum_{j=0}^4y^j+\frac{y^5}{1-Ry}\right).$$
The finite suffix contribution is at most $0.347088445$, the large-terminal contribution at most $0.186419102$, and the remaining infinite tail at most $0.000164897$. The sum is below $0.534$. This count uses only the first arm for these longer words.

To translate the fraction into an obstruction, take any finite bound on both meeting clocks. Its finitely many possible words induce finitely many ternary balls. The strict mass gap leaves a residue class disjoint from those balls. Choose positive integers arbitrarily close to $b^*$ in the binary residues and in that ternary class by the Chinese remainder theorem. For sufficiently close binary approximation all relevant parity words at these starts specialize to the centre, including those of a proposed helper with a fixed binary denominator. The finitely many isolated equalities and slopes above one can be avoided by making the start large. This contradicts coverage. The same argument uses only the first link for on-row chains. No positive-density conclusion for all integers is needed.

The lower bound is a paper proof plus exact computation. The two-helper upper bound is checked in Lean. The result concerns a specific size-based construction on the earlier full row, without a conclusion on every possible proof of the guarded obligations.
