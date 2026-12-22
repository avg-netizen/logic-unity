# Two results on row 314

## Two smaller helpers at the outstanding centre

The [22 December summary](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-053ba444d0) left $-142/17$ open in the lagged-helper analysis. I get different answers for one and two helpers, with price measured by physical size.

For every $b\equiv82\bmod576$ with $2^{33}\mid17b+142$, take
$$
c=(729b+1150)/1024,\qquad
d=(1594323b+981098)/2097152.
$$
Both are positive integers congruent to $1\bmod9$, strictly below $b$. With the shortcut step $T$ they satisfy
$$
T^{16}b=T^6 c,\quad T^{14}(9c-1)=T^3 d,\quad T^{12}(9d-1)=T^{33}(9b-1).
$$
For any invariant $P$, writing $Q_b=[P(b)\leftrightarrow P(9b-1)]$, we have $Q_c\land Q_d\Rightarrow Q_b$. [Chain.lean](Chain.lean) checks the formulas and this implication. The helpers have residues 14 and 28 modulo 64. Their rank inequalities would need separate justification.

For **one** smaller helper, allow both orientations and arbitrary fixed clock bounds. On $v\equiv3061\bmod6561$ in the independent ternary coordinate, the union of possible cells has conditional mass at most $0.5336724425$. The proof uses the potential for the cycle through $-260/17$, a suffix count modulo $3^7$ and six short candidates. All six fail the other arm. The same six also fail the row-82 condition for a first helper. Thus arbitrarily many helpers confined to that row still cannot cover the fibre with bounded clocks. [Argument and exact replay](Centre.md). This part is a paper proof with computation.

## Three calls for the later normalized test

On the [later line](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerFiveHundredTwelfthRank.lean&raw=1), put $x=506+19683n$ and $F(x)=[P(x)\leftrightarrow P(3x-2)]$. This is a different binary prefix. For $2^{68}\mid x+1$ take
$$
a=3359232(x+1)-38860,\quad b=3^{25}(x+1)/2^{19}-19177,\quad
c=196608(x+1)-201868.
$$
All three lie on the same line and leave that binary class. The clock pairs $(11,20),(77,49),(49,84),(29,13)$ give the chain from $x$ through $a$, backwards through $b$, forwards through $c$, to $3x-2$. Hence
$$
F(x)\ \longleftrightarrow\ (F(a)\longleftrightarrow (F(b)\longleftrightarrow F(c))).
$$

[Depth.lean](Depth.lean) checks this identity. [Stage.lean](Stage.lean) gives a guarded reduction using the old rank's row restriction, physical floor and minimality in [PowerOrbitTail](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerOrbitTail.lean&raw=1). Every newly active address under the changed rank must belong to one of the three families above and has a unique active old source. `Promotion.remaining_iff` retains the original cheaper hypotheses at that source as well as the new cheaper hypotheses at its child.

**The unresolved step** is to settle the surviving comparisons using those hypotheses. A bounded-clock same-line strategy with all helpers at most $256x$ cannot work uniformly, by the [counting argument](Counting.md). An explicit infinite progression already obstructs that strategy through 20 steps on both clocks in [Barrier.lean](Barrier.lean).

The standalone [proof bundle and replay instructions](README.md) separate the Lean theorems from the mathematical arguments with finite computation. The public rank hypotheses are inputs to the local development. No Principia server check or solution of the open steps is claimed.
