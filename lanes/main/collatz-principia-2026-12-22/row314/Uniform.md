# How much growth does a uniform chain need?

Let $T(z)=z/2$ at even starts and $(3z+1)/2$ at odd starts. Let $P$ be any predicate satisfying $P(z)\leftrightarrow P(Tz)$ on the natural numbers. Put

$$
X(n)=506+19683n,\qquad Y(n)=3X(n)-2,\qquad
Q(n)=[P(X(n))\leftrightarrow P(Y(n))].
$$

The [published Lean reduction](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerFiveHundredTwelfthRank.lean&raw=1) uses exactly these comparisons. In this note $x=X(n)$. A helper $c$ lies on the same progression, so $c=X(m)$ with $m\ge0$. Traversing the helper means using $P(c)\leftrightarrow P(3c-2)$ in either direction. A **meeting** joins two intermediate values $u,v$ by $T^i u=T^j v$. Both clocks are nonnegative and they may differ. A chain starts at $x$, alternates meetings and helper traversals, and ends at $3x-2$.

## Model and result

Choose a finite binary depth $D$. A uniform chain has a fixed ordered list of affine functions $c_i(x)$, each distinct from the identity, with a fixed orientation per step. It must work for every sufficiently large $x$ on the progression with $2^D\mid x+1$. Each helper must itself be on the progression. The meeting clocks have a common finite bound, though they may vary with $x$. Its cost is the largest slope of the helpers in $x$, equivalently the largest asymptotic physical size ratio. The question minimizes cost over **all** such finite depths and clocks. This allows growth, real coefficients and any finite length within the stated limit. The proof will force the relevant coefficients to be rational.

**Theorem.** The following costs are sharp. The third row attains the global minimum for arbitrarily many helpers in this model.

| Maximum number of helpers | Minimum cost | One sufficient $D$ | Clocks, listed from left to right |
|---|---:|---:|---|
| 1 | 84,934,656 | 136 | $(12,32),(156,136)$ |
| 2 | 18,874,368 | 124 | $(14,20),(79,94),(145,124)$ |
| 3 or more | 3,359,232 | 70 | $(11,20),(79,88),(80,80),(46,28)$ |

The upper bounds have Lean proofs. The lower bounds below are paper arguments with the finite exact computation in [optimum.py](optimum.py). The depths in the table suffice with integral helper slopes. [Depth.md](Depth.md) improves the last row to 68 with one dyadic slope and gives both sharp precision bounds at minimum growth. The conclusion concerns a single list that works on a full binary neighbourhood. Allowing different functions on different ternary classes changes the problem. [Counting.md](Counting.md) proves a weaker lower bound for that broader setting.

## Explicit upper bounds

Write helpers by their *indices* $m$, so the actual comparison starts at $506+19683m$. All traversals go left to right except the middle one of the three-helper chain.

| Chain | Index or indices in traversal order |
|---|---|
| One | $2187736+84934656n$ |
| Two | $292030+11337408n,\ 486159+18874368n$ |
| Three | $86526+3359232n,\ 6751+262144n,\ 6745+262144n$ |

For the first row, [Reroute.lean](Reroute.lean) proves `hard` and `lane_ok`, and [Frontier.lean](Frontier.lean) proves `Link.sound`. For the other two rows see [Uniform.lean](Uniform.lean). For example, if $2^{70}\mid x+1$, call the three indices $A,D',E$ in order. The identities are

$$
\begin{aligned}
T^{11}x &= T^{20}X(A),&
T^{79}Y(A) &= T^{88}Y(D'),\\
T^{80}X(D') &= T^{80}X(E),&
T^{46}Y(E) &= T^{28}Y(n).
\end{aligned}
$$

Hence $Q(n)\leftrightarrow[Q(A)\leftrightarrow(Q(D')\leftrightarrow Q(E))]$. An odd number of the three comparisons must fail if the original one fails. In particular, knowing them all suffices. Each of these three indices leaves the difficult binary class, since the new values of $X+1$ are $5,8,6$ modulo 16. The step can therefore be applied to the whole class without needing the same step again. The signed identity is valid for every invariant $P$.

## Why the first arm is so restrictive

Consider $x$ tending to $-1$ in the binary residues while increasing without bound as an ordinary integer. Such starts exist by the Chinese remainder theorem. In particular we can use a sequence with $2^j\mid x+1$ at the $j$th term. Pass to a subsequence where the bounded meeting clocks and all finite parity words are fixed. A length-$t$ shortcut word with $m$ odd steps is affine, of slope $3^m/2^t$. Equality at infinitely many $x$ is an affine identity. Following the chain from its first meeting shows successively that every helper has strictly positive slope of the form $\lambda=2^e3^{-a}$ for integers $e,a$. The factor 3 in the upper arm accounts for a possible shift of $a$.

Put $c(x)=N+\lambda(x+1)$. On our full progression the increment $2^D3^9$ is allowed. The output increment must be a multiple of $3^9$, so $a\le0$. By taking $x+1$ divisible by a sufficiently large power of 2 we get $N\in\mathbb Z$. Its precise ternary condition is
$$N+507\lambda\equiv506\pmod {19683}.$$
Powers of 2 in denominators are units here. Since the coefficients have fixed binary denominators, all the parity words on our subsequence agree with the true words at the integer centres for large $j$. We can evaluate every meeting at $x=-1$. At that centre the initial and final arms lie on two disjoint cycles, $-1$ and $-5\to-7\to-10\to-5$. A direct meeting is impossible.

Use $s=0$ if the first contact is with $c$, and $s=1$ if it is with $3c-2$. Its centre $z$ is respectively $N$ or $3N-2$. It must reach $-1$. Let $d$ count even steps up to $-1$. Extra winding adds only odd steps. Matching slopes with the all-odd initial arm gives

$$e-a=d-s,\qquad \lambda=2^{d-s}(3/2)^{-a}.$$

To enumerate such $z$, use $w=-z-1$. The only starts reaching $-1$ are negative. An even step in $z$ reverses as $w\mapsto2w+1$. An odd step reverses as $w\mapsto2w/3$ when $3\mid w$. At zero this is a loop and elsewhere a strict decrease. Starting with $\{0\}$, applying one reverse even step and closing under reverse odd steps gives the next exact layer. Also $w\le2^d-1$.

It suffices to search up to the one-helper upper bound $L=84934656$. Since $2^{27}>L$ and $(3/2)^{48}>2L$, all first contacts have $d\le27$ and $0\le-a<48$. These are proved bounds on the full search. [line.py](line.py) generates the 85,445 possible terminals, including the zero layer. The congruence and orientation checks in [optimum.py](optimum.py) leave 18 nonidentity first contacts. The smallest has $N=-38860,e=9,a=-8,s=0$, giving $3359232$. This proves the lower bound at every length.

## The last arm and the one-helper optimum

For an integer $z$ reaching $-5$, let $t,m$ count time and odd steps to that point, and write $B(z)=2t-3m$. Adding a winding adds $(3,2)$ and does not change $B$. A node of centre $z$ and slope $2^e3^{-a}$ has the invariant
$$J=B(z)-2e+3a.$$
Meeting nodes share $J$. This follows by continuing both meeting paths equally to $-5$ and equating slopes. For $3x-2$ the value is $-3$. For the upper arm of a helper use $a-1$ instead of $a$. With $s$ as before, the other arm of the first helper must reach $-5$ and satisfy
$$B(\text{other})=2e-3(a+s).$$

The finite check follows each of the 18 other arms until $-5$ or a repeated integer, with an assertion on termination. Exactly one possibility remains, with $N=-662398,e=20,a=-4,s=0$. Its slope is $84934656$ and its two clocks are witnessed above. This proves sharpness for one helper. These finite traces use no unproved general claim about negative orbits.

## Two-helper lower bound

Restrict the first list further to slopes at most $L_2=18874368$. Its entries are precisely

* $N=-38860$, $e=9-u$, $a=-8-u$, $s=0$, for $0\le u\le4$.
* $N=-197020$, $e=24$, $a=0$, for either orientation.

Both arms of the second kind reach $-1$ with even counts 24 and 25. Their slope-adjusted counts $d-e+a$ (use $a-1$ on the right) are both zero. They are loops in this comparison and cannot help. More explicitly, any second helper meeting the exit of such a loop and ending at the target satisfies the same two necessary first- and last-arm tests as a single helper. Those tests have no nonidentity solution at this price.

For the first kind the other arm has centre $-116582$ with $B=36$, hence $J=-9-u$. The last helper must now have both arms in the $-5$ basin, with one invariant $-3$ and the other $-9-u$. The only remaining issue is bounding its search without cutting off large integers arbitrarily.

**Basin bound.** In $w=-z-1$ put $K=1000$ and $R=2K/(K-1)$. Until first entry into $0\le w\le K$, each step either multiplies $w$ by $3/2$ or sends it to $(w-1)/2\ge w/R$. If $E,O$ count the two types in even, odd order for $z$, then
$$K\ge w(3/2)^O R^{-E}\ge w R^{-(2E-O)/2}$$
because $R\le9/4$. The entry lies in $[(K-1)/2,K]$. Direct verification inside the box gives minimum $B=0$ and band minimum 14. Thus for a given $B$,
$$|z|\le 1+K R^{\max(0,\lceil(B-14)/2\rceil)}.$$

Write $p=2e-3a$ for the final helper and $v=-a\ge0$. Its squared slope is $2^p(9/8)^v$. If the node facing the target is the lower arm, then $B(N)=p-3$. If it is the upper arm, $B(3N-2)=p$. Consequently $0\le p\le\lfloor\log_2 L_2^2\rfloor$. For fixed $p$ the parity of $v$ is fixed. From $v=8$ onwards the congruence is simply $N\equiv506\bmod19683$. Replacing any larger $v$ by 8 or 9 of matching parity preserves both necessary invariants and the congruence and only lowers cost.

The function `final_cells` scans that bounded interval in the required residue for each $p,v$ and orientation. It finds 331 last-arm candidates with both nodes in the basin. Matching the remaining invariant to the first list, the minimum of the two slopes' **maximum** is $18874368$. It occurs with $u=3$ and the second helper $N=-236473,e=21,a=-2$, facing the target with its upper arm. This is the chain in the table. All finite minima are comparisons of exact integers or fractions.

The single uniform chain assumption matters. The lower bounds for one, two and three helpers do not price an algorithm allowed to inspect arbitrarily many ternary digits and select different helpers.
