# Exact finite balances for ternary windows of every fixed width

22 December 2026 · Mathematical proof · No claim of formal verification for this file

## Result

Fix a window width. An additive score may pay for every ordinary trit window by **any polynomial in its position and the total length**, chosen separately for each window. It may also use a polynomial in the length chosen by the **joint pattern of both ends** of the numeral. The coefficients may be arbitrary real numbers.

On the integers coprime to 3, weak decrease on all sufficiently large steps forces such a score to be **constant**. The same result holds on the leading-1 section with the exact return map of [Principia Round 17, equations (3)–(6)](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-17-output.md). In both cases it suffices to test even runs and odd runs arbitrarily close to $-1$ modulo a fixed power of 3.

In particular, there are **exact finite positive integer balances at every width and above any floor**. The balance can contain any preassigned finite list of sufficiently large steps on these units. The argument proves existence for each fixed set of features. One may require the weighted proportion of odd shortcut departures to lie strictly above $\log_3 2$ or strictly below it (§7). The size of the balance may depend on the features and the floor.

**For the original centred-window family, §8 gives more.** The exact parity-price threshold is a maximum cycle mean on the leading trits. A single finite balance realizes each extremal mean at every floor by padding. For the width-specific question, read §§2–3, the first paragraph of §4, the separation argument of §6, then §8.

[Principia's research routes](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=routes) give a uniform-drift obstruction for a score affine in position with a bounded correction. The comparison below uses the same long even and odd runs, with a finite circulation argument for the interior weights. [Freelan's finite certificates](https://rstation.ai/problems/collatz/papers/189/v1) treat specific widths. Here a local multiplication graph, a pair of long runs, and finite-dimensional separation give exact balance. A bounded correction is covered for **uniform** drift only.

## 1. Statement and conventions

Let $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. Work with either of the following choices.

* $S=T$ on the positive integers coprime to 3.
* On those same integers with leading ternary digit 1, let $S$ take the first positive return under $T$ to leading digit 1. We only use starts at least 3.

The second choice is the arithmetic form of Round 17. If $n$ begins with 10, then $Tn$ begins with 1. If it begins with 11 or 12, then $Tn$ begins with 2 and $T^2 n$ begins with 1. These facts follow by applying the two branches to the intervals with the specified leading digits. In particular, a shortcut path between two section points, staying above 2, is a concatenation of return steps. All these maps preserve being coprime to 3.

Write $n$ with $L$ trits $x_0,\ldots,x_{L-1}$, **units first**, including the leading trit. Let $1\le k\le m$. For $L\ge m$, let $a$ be the leading $m$ trits, $b=n\bmod 3^m$ the bottom $m$ trits, and $w_i=(x_i,\ldots,x_{i+k-1})$. Consider
$$
 F(n)=H_{a,b}(L)+\sum_{i=0}^{L-k} P_{w_i}(i,L). \tag{1}
$$
All polynomials have finite degree. We can take one common upper bound $d$ on total degree. This includes sentinel windows. The finitely many truncated windows are payments at the ends, and moving the origin or reversing position replaces $i$ by an affine expression in $i,L$. Removing the implicit leading 1 in the section changes one end and translates length by 1. Finitely many different window widths can be read with the largest one and end terms.

Fix any $s\ge 1$. Call an $S$ step **tested** if its constituent shortcut steps are all even departures, or are all odd departures from $-1\bmod 3^s$. Here “even” and “odd” refer to the departing integers. The test is a restriction to a subset of genuine steps.

**Theorem.** Suppose $\beta$ is bounded and $(F+\beta)(Sn)\le (F+\beta)(n)$ for every sufficiently large tested start.

1. $F$ is bounded on the chosen domain at lengths $L\ge m$. In particular a fixed positive drop of $F+\beta$ is impossible.
2. If $\beta=0$, $F$ is constant on that domain at all lengths $L\ge m$. This conclusion holds even when the inequalities were only assumed far above that length.

For example, strict decrease in Round 17 cannot be provided by (1), even if the positive drops are allowed to tend to zero. A finite lexicographic list of such coordinates fails as well. The certificate argument in §6 gives the latter conclusion directly.

## 2. Comparing periodic words by doubling

At highest total degree $d$ put
$$
  p_w(t)=\sum_{u+v=d} [i^u L^v] P_w\,t^u.
$$
For each $u+v=d$ write $W(w)=[i^uL^v]P_w$. We first prove that the cyclic mean of $W$ on the trits of any periodic input agrees with the cyclic mean on its output under base-3 multiplication by 2. A cyclic mean counts windows across the join, using as many laps as needed.

Read trits from the bottom. With input $x\in\{0,1,2\}$ and carry $c\in\{0,1\}$, output $y=(2x+c)\bmod 3$ and take the new carry $\lfloor(2x+c)/3\rfloor$. Take the finite directed graph whose edges are length-$k$ paths of this machine, joining their length-$(k-1)$ prefix and suffix paths. A path of length zero is a carry state. An edge $e$ has input and output windows $X_e,Y_e$. For fixed $t$ give it weight
$$
       D_e(t)=p_{Y_e}(t)-p_{X_e}(t).
$$

Every directed cycle has nonnegative total weight at every $0<t<1$. To see this, choose $0<\alpha<\gamma<1$. Construct an integer $x$ of length $L$ whose digits in the interval of positions $[\alpha L,\gamma L]$ repeat the input cycle, with the corresponding carries. Fill the rest with zeros except for a bottom 1, a top 12 (written most significant first), and at most a bounded number of joining trits. The bottom 1 starts the zero region with carry 0. A 2 sets carry 1 when needed and a 0 clears either carry. A bounded adjustment makes the repetitions whole laps. Both $x$ and $2x$ are units with leading 1, and $2x$ has length $L+1$. The step $2x\to x$ is tested for either choice of $S$.

Divide the inequality at that step by $L^{d+1}$ and take the limit through large $L$. The boundary terms, the extra top trit, the bounded correction and the bounded number of transition windows contribute zero in the limit. On the zero regions the leading contributions cancel. Replacing $L+1$ by $L$ in the leading terms has vanishing normalized cost. On the repetitions, each of the $p$ edges of the cycle occurs once per lap. The resulting Riemann sum gives
$$
   \int_\alpha^\gamma \frac1p \sum_{e\text{ in the cycle}} D_e(t)\,dt\ \ge 0.
$$
Continuity and arbitrary $\alpha,\gamma$ give the assertion.

In fact every cycle has weight zero. The flow with one copy of every edge is a circulation since each carry has three incoming and three outgoing transitions. Each input block occurs twice, once per initial carry. Each output block also occurs twice, since the final carry and the output block uniquely determine the input block and initial carry by backward division of $3c'+y$ by 2. The total weight of that flow is therefore zero. Removing any simple cycle leaves a nonnegative circulation, which splits into cycles. Thus every simple cycle has weight zero, and so does every closed walk. This holds as a polynomial identity in $t$. Taking coefficients proves the assertion about $W$.

## 3. A finite lift of every zero-total circulation

Put $K=3^{k-1}$ and $N=3K$. Encode a trit block by its ordinary ternary value, with the first trit encountered at the units position. The ordinary window graph has edge $x\in[0,N)$ from $x\bmod K$ to $\lfloor x/3\rfloor$. Let $\partial$ denote outgoing minus incoming mass. A circulation is a signed edge array $a$ with $\partial a=0$.

Encode a multiplication path of length $k$ by $z=2x+c\in[0,2N)$, where $x$ is the input block and $c$ the carry entering its low end. Its source and target vertices are $z\bmod 2K$ and $\lfloor z/3\rfloor$. Its output window is $z\bmod N$. Thus the difference between output and input window counts on one edge is
$$
            f_z=\mathbf e_{z\bmod N}-\mathbf e_{\lfloor z/2\rfloor}.
$$

**Lift lemma.** Every zero-total circulation $a$ on ordinary windows equals $\sum_z h_z f_z$ for some nonnegative circulation $h$ on multiplication paths. Rational data admit rational $h$.

For an array $u$ on residues modulo $n$ use the linear operator
$$
       (B_n u)_i=2u_i-u_{2i\bmod n}-u_{(2i+1)\bmod n}.
$$
Its image has total zero. Its kernel contains only constants, since a maximizing index of a kernel element has both children maximizing too. In $j$ steps the descendants cover $2^j$ consecutive residues, eventually the entire group. Thus every zero-total array is in the image, also over the rationals by elimination.

Solve $B_N u=a$ and set $h_z=u_{z\bmod N}$. The projected difference is exactly $a$. At a machine vertex $j$ the outgoing-minus-incoming mass of $h$ is $(\partial u)_{j\bmod K}$. The outgoing edges have indices $j,j+2K,j+4K$ and the incoming ones $3j,3j+1,3j+2$. Projecting their vertex imbalances to the output and input vertices, respectively $j\bmod K$ and $\lfloor j/2\rfloor$, gives
$$
        0=\partial a=B_K(\partial u).
$$
Since $\partial u$ has total zero, it vanishes. Finally we may add a common constant to all entries of $u$ to make $h$ nonnegative. This proves the lemma.

By §2, summing $W$ against the projection of any machine cycle gives zero. The same holds for every nonnegative machine circulation by cycle decomposition. Apply the lift lemma to an ordinary cycle normalized to mass 1 minus the uniform flow of mass 1 on all ordinary edges. Thus the mean of $W$ on every ordinary cycle equals $\overline W=N^{-1}\sum_w W(w)$. This step uses only finite graphs. [Construction.md](Construction.md) gives an exact integer algorithm and a direct construction of the width-specific certificates.

In the ordinary graph of overlapping $k$-trit windows, every cycle now has sum zero for $W-\overline W$. The graph is strongly connected. Summing along paths to a fixed vertex gives a function $G$ with
$$
 W(w)=\overline W+G(w_{\rm prefix})-G(w_{\rm suffix}), \tag{2}
$$
where each vertex has $k-1$ trits. Path independence follows by closing both paths with the same return path. For $k=1$ there is one empty vertex.

## 4. Eliminating one polynomial degree

Apply (2) separately to all the coefficients of total degree $d$. Write $J=L-k$ and let $G_i$ be $G$ on the length-$(k-1)$ block beginning at $i$. Then
$$
 \sum_{i=0}^J i^u(G_i-G_{i+1})
 =0^u G_0-J^u G_{J+1}+
   \sum_{i=1}^J (i^u-(i-1)^u)G_i ,
$$
using $0^0=1$. After multiplication by $L^v$, the two boundary contributions have degree at most $d$ in $L$. The interior has degree at most $d-1$ and may start at zero by adjusting the low-end term. The constant parts of (2) use $\sum_{i=0}^J i^u$, a polynomial in $L$ of degree $u+1$ by telescoping binomial polynomials. We obtain an **exact identity** for $L\ge m$,
$$
 F(n)=c L^{d+1}+L^d\Psi(a,b)+F_{<d}(n), \tag{3}
$$
where $F_{<d}$ has form (1) of degree at most $d-1$, and is zero for $d=0$. The identity is algebraic, including at lengths below the hypothesized drift threshold.

Put $\theta=\log_3 2$. It is irrational since no positive power of 2 equals a power of 3. The phase $\xi(n)=\{\log_3 n\}$ lies in $[0,1)$ for the full map and in $[0,\theta)$ on the section. Every allowed leading $m$-trit block occupies an interval of positive length, and its interior contains phases of positive integers. This follows by scaling an interval of positive mantissas by a sufficiently large power of 3. Multiples of $\theta$ are dense modulo one, also when the multiplier is restricted to positive multiples of any fixed integer. For instance, the pigeonhole principle gives arbitrarily small nonzero rotations in one direction and iterating one such rotation visits every interval longer than its mesh.

Choose $t$ a positive multiple of the order of 2 modulo $3^m$. Choose an integer $q$ so the phases of $q$ and $2^t q$ lie inside allowed top-block intervals, with respective prefixes $a,a'$. Such choices exist for arbitrarily large $t$. We can also prescribe any two allowed prefixes and obtain a suitable $t,q$ by the density just noted. Put
$$
 j=L(2^t q)-L(q)=\lfloor \xi(q)+t\theta\rfloor .
$$
Fix any unit residue $1\le b<3^m$. Use two paths, taking $M$ large at fixed $t,q,b$,
$$
 2^t(3^M q+b)\ \xrightarrow{t\ {\rm halvings}}\ 3^M q+b,
 \qquad
 3^M2^t q-1\ \xrightarrow{t\ {\rm odd\ steps}}\ 3^{M+t}q-1 . \tag{4}
$$
In the second path the $i$th state is $3^{M+i}2^{t-i}q-1$, so all departures are odd and are $-1\bmod 3^s$ for $M\ge s$. For either map the paths are made entirely of tested steps after grouping by returns when required. The endpoints are in the domain, since the prescribed top blocks are interior and the perturbations are fixed. All intermediary states exceed any fixed threshold for large $M$.

The first path has bottom residue $b$ at both ends. In the second it is $b_* = 3^m-1$ at both ends. The top blocks change from $a'$ to $a$ and the source-minus-target length differences are $j$ and $j-t$. Within each path, all but a bounded number of aligned trits agree, thanks to the zeros or twos in the middle. For $d\ge1$ the difference of the two $F_{<d}$ values is $O_{t,q,b}(M^{d-1})$. Indeed only boundedly many windows change or are added. At common windows changing $L$ by a bounded amount lowers the polynomial degree by one, giving $O(M^{d-2})$ per window for $d\ge2$ and zero for $d=1$.

Telescope the weak inequalities, divide by $M^d$ and let $M$ tend to infinity. For $d=0$ and bounded $\beta$ allow an error $K=2\|\beta\|_\infty$ on the right, and otherwise put $K=0$. Thus
$$
\begin{aligned}
 (d+1)c j+\Psi(a',b)-\Psi(a,b)&\ge -K,\\
 (d+1)c(j-t)+\Psi(a',b_*)-\Psi(a,b_*)&\ge -K .
\end{aligned} \tag{5}
$$
Since $j/t\to\theta\in(0,1)$ and $\Psi$ takes only finitely many values, the first inequality forces $c\ge0$ and the second $c\le0$.

When $K=0$, varying the two prefixes in the first inequality in both orders shows that $\Psi$ depends only on $b$. Apply the same comparison to the single halving $2(5\cdot3^M+b)\to 5\cdot3^M+b$. Both 5 and 10 have leading trit 1 with phase interior to the section. The result is $\Psi(2b\bmod 3^m)\ge\Psi(b)$. Doubling permutes the units in one cycle. Indeed the order modulo 3 is two, and $v_3(4^{3^i}-1)=i+1$ by cubing, so the order modulo $3^m$ is $2\cdot3^{m-1}$. Consequently $\Psi$ is constant on the domain.

For $d\ge1$ absorb that constant times $L^d$ into degree $d-1$ by the identity
$$
 L^d=(k-1)^d+\sum_{i=0}^{L-k}\big((i+k)^d-(i+k-1)^d\big).
$$
This proves the induction step on the domain. At degree zero (3) is bounded, and is constant if $\beta=0$. A bounded $F+\beta$ cannot have a uniform positive drop since (4) gives arbitrarily long tested paths, with at least $t/2$ returns for the section. This proves the theorem.

## 5. The features to balance

Use a vector $V(n)$ with the following integer entries.

* For each $a,b$ and $0\le v\le d$, use $L^v$ times the indicator of that joint boundary pair.
* For each $w$ and $u,v\ge0$ with $u+v\le d$, use $\sum_{i:w_i=w} i^u L^v$.

Every linear functional on $V$ is a score of the form (1). The same construction permits any finite selection of these features, or fewer boundary observations. By taking a common maximum degree, window size and boundary size, finitely many such scores can be considered simultaneously.

## 6. A finite positive integer certificate above any floor

Choose $N\ge 4\cdot 3^m$, as large as desired. Each $S$ step from $n\ge N$ ends at $Sn\ge n/4$, so both ends are within the exact formula. Set $\Delta_n=V(n)-V(Sn)$ and let $U$ be the real span of all tested differences from $n\ge N$ on the chosen domain.

For every nonzero $y\in U$ some tested difference has $\langle y,\Delta_n\rangle<0$. Otherwise the theorem with $\beta=0$ makes $y\cdot V$ constant, hence $y$ is orthogonal to $U$, a contradiction. In fact every vector orthogonal to $U$ gives a constant score on the domain at lengths at least $m$ by the very same argument. Thus **every** difference between such domain points belongs to $U$, even if the pair is outside the tests.

For $U\ne0$, compactness of its unit sphere gives finitely many tested differences for which every direction has negative dot product with at least one of them. Their convex hull contains 0 in its interior relative to $U$, by finite-dimensional separation. Hence their nonnegative cone equals $U$. When $U=0$, every relevant difference is already zero.

Take any nonempty finite list of prescribed genuine steps in the domain with starts at least $N$. Express the negative of the sum of their differences as a nonnegative combination of the finite tested differences. The coefficients may be chosen rational. For instance choose a representation with minimal support, whose columns must be linearly independent since a dependence allows elimination of one coefficient while keeping the others nonnegative. Solve on an invertible minor. Clearing denominators and omitting zero weights gives positive integers $\lambda_j$ with
$$
   \sum_j \lambda_j V(n_j) = \sum_j \lambda_j V(Sn_j)
$$
and all prescribed steps present. This is also an existence proof of a terminating search by increasing finite enumerations with exact rational feasibility tests. It gives no useful general size bound.

**Consequences.** Even weak decrease on the added steps and strict decrease on a single prescribed one is impossible for a score in the class. For a finite lexicographic stack use the same balance for all coordinates. The first coordinate is nonincreasing so every difference there must vanish, and the same argument continues down the stack. There is no implied cycle of integers. The matching is only of the selected features.

Coprimality matters for the constancy assertion. The indicator of divisibility by 3 is nonincreasing for the full shortcut map and can drop on a multiple of 3. Restricting to units still suffices to disprove a proposed strict rank on all positive starts. The result does not cover general nonlinear processing of the feature vector, arbitrary length-indexed tables, a growing window, or an arbitrary ordinal assignment.

## 7. Crossing the critical odd fraction in both directions

The balances can satisfy the quantitative requirement used in [Freelan's Lemma 5 and discussion of prices](https://rstation.ai/problems/collatz/papers/189/v1). Write $\ell_n$ for the number of shortcut departures in the $S$ step and $o_n$ for the number of odd ones. In the full-map case $\ell_n=1$. At any chosen floor as in §6 there is a finite integer balance with
$$
 \frac{\sum_n\lambda_n o_n}{\sum_n\lambda_n \ell_n}>\theta=\log_3 2,
$$
and another with ratio strictly below $\theta$. Either may include any prescribed finite list as in §6.

To prove this, augment the differences by one real coordinate,
$$
             (\Delta_n,\ o_n-\theta\ell_n).
$$
Suppose a real linear functional $(y,z)$ is nonnegative on every augmented tested difference. For $F=y\cdot V$ this says
$$
 F(n)-F(Sn)\ \ge\ z(\theta\ell_n-o_n). \tag{6}
$$
The right side is bounded in absolute value. Repeat §§2–4 down to degree zero. The single-step error disappears on division by $L^{d+1}$ in §2, even when $d=0$. At positive degree the total error along either path (4) is at most $t|z|$, with $t$ fixed while dividing by $M^d$. Hence every positive degree is eliminated just as before. At degree zero (3) gives exactly $F=cL+\Psi(a,b)$.

The even and odd paths (4) now give
$$
\begin{aligned}
 c j+\Psi(a',b)-\Psi(a,b)&\ge z\theta t,\\
 c(j-t)+\Psi(a',b_*)-\Psi(a,b_*)&\ge z(\theta-1)t .
\end{aligned}
$$
Dividing by $t$ along arbitrarily large admissible $t$ yields $c\ge z$ and $c\le z$. Put $c=z$ and take the same prefix $a'=a$ in the even inequality. This forces $z(j-\theta t)\ge0$. Both signs of $j-\theta t$ occur. Indeed this difference is $\xi(q)-\xi(2^t q)$. A small positive rotation and a small negative rotation, with $t$ still a multiple of the order modulo $3^m$, can each keep both phases in the same open prefix interval. Thus $z=0$. The original theorem now makes $F$ constant.

Consequently the only functional nonnegative on all the augmented tested differences, restricted to $U\times\mathbb R$, is zero. As in §6, finitely many of those differences positively span this space. In particular each of $(0,1)$ and $(0,-1)$ is a nonnegative real combination. We may subtract the sum of any prescribed augmented differences before taking the combination and add them back afterward.

For either sign restrict to the finite support of positive coefficients. The equations in the **original** coordinates $\sum_n\lambda_n\Delta_n=0$ have integer coefficients, so the real nullspace has a rational basis by Gaussian elimination. Approximate the positive solution within that nullspace by a rational one, keeping all coefficients positive and the strict sign of the last sum. Clearing denominators proves the claim. This step uses strict signs, never an exact rational equality with the irrational threshold.

For $S=T$, summing a putative bound $F(Tn)-F(n)\le A-B\,\mathbf 1_{\text{odd}}(n)$ with $B>0$ against the upper balance gives a contradiction whenever $A/B\le\theta$. It covers $A=5,B=8$. For $S$ on the section the same statement holds with the price $A\ell_n-B o_n$. The integer ratio test for a concrete certificate is simply $3^{\sum\lambda_n o_n}>2^{\sum\lambda_n\ell_n}$. The two finite Lean tables accompanying this note certify different, position-specific feature classes. They are not claimed as examples of this quantitative theorem.

## 8. Exact parity-price cutoffs and one witness for every floor

For the narrower family in the [width-specific question](https://rstation.ai/problems/collatz/papers/189/v1), there is a sharper conclusion. In this section take $S=T$ on **all** positive integers. Use centred windows of width $k=2r+1$, $r\ge1$, with distinct low and high sentinels. Sum $P_w(i)$ over the genuine centres $i$ from the units end. Fix any finite degree bound $D\ge0$. The original score uses $D=1$. Here the polynomials depend on position alone. A separate length multiplier on a low-end window would change the padding argument.

Put $m=2r$ and $H=3^{m-1}$. Form a directed graph on the possible leading $m$-trit integers $H\le p<3H$. Give each departure weight $d(p)=\mathbf1_{p<2H}$ and use the following successors.
$$
 \mathcal Q(p)=
 \begin{cases}
 \{\lfloor 3p/2\rfloor,\ \lfloor 3p/2\rfloor+1\}, &p<2H,\\
 \{\lfloor p/2\rfloor\}, &p\ge 2H .
 \end{cases}
$$
Write $\lambda_-,\lambda_+$ for the minimum and maximum cycle means of $d$, respectively.

**Sharp threshold.** For $B\ge0$, a score of the indicated family satisfies
$$
             F(Tn)-F(n)\le A-B e(n),\qquad e(n)=n\bmod2, \tag{7}
$$
at all sufficiently large inputs if and only if $A\ge B\lambda_+$. On the feasible side one can take a score independent of position. No lower bound on $F$ is imposed.

**Uniform padding with attainment.** Choose any simple directed cycle of this graph. There is one finite list of weighted base steps, with positive integer multiplicities, whose odd fraction equals the mean of that cycle. All scores in this family balance after **every** padding by at least $m$ low trits with the departure parity. The bases and multiplicities are independent of the desired floor. In particular both extrema are attained. For width five the supplied list attains the upper one.

### 8.1. Rigidity on the padded steps

Use only even $n\equiv 0\bmod 3^m$ and odd $n\equiv-1\bmod 3^m$, with any sufficiently high starting floor, say $n\ge4\cdot 3^k$. These are exactly the two padded forms
$$
       E_{e,m}(x)=3^m(x+e)-e,\qquad e=x\bmod 2,
$$
apart from the size cutoff. Both ends of each step have the same bottom $m$ trits, since $T(E_{e,m}(x))=E_{e,m}(Tx)$.

Suppose merely that $F(n)-F(Tn)$ is bounded below on these steps. Then at every length $L\ge k$,
$$
                 F(n)=c L+\psi(a)+\phi(b), \tag{8}
$$
with $a,b$ the top and bottom $m$ trits. Here is how to apply §§2–4 under the different testing restriction.

* On ordinary windows, shifting the index from centre to first position gives polynomials in $i$ alone. The low sentinel terms form a function of $b$ alone. The high sentinel terms give a polynomial in $L$ depending on $a$ alone.
* In §2 set the bottom $m$ trits of $x$ to zero instead of using a bottom 1. The carry entering the long zero region is still zero. The lower bound on differences is enough after division by $L^{d+1}$. The argument through (2) is unchanged.
* The summation by parts in §4 has $v=0$ for every leading window coefficient. Low boundary terms are independent of length. Interior terms of lower degree remain polynomials in $i$ alone. At each positive degree $d$ the coefficient $\Psi$ in (3) therefore depends only on the top $m$ trits. For the first path of (4) use $b=0$, and keep the second path unchanged. All steps now belong to the padded tests. A fixed per-step error costs at most a constant times $t$ before dividing by $M^d$. This proves (5) with $K=0$ at positive degree. The same two signs force $c=0$ in (3) at that degree, and the even rotations make the top coefficient constant. Absorbing its multiple of $L^d$ preserves the form of the lower-degree terms.
* At degree zero, (2) followed by telescoping gives (8) directly. If $F$ is weakly decreasing on the tested steps, the two paths again force the slope in (8) to vanish and the top function to be constant. The low function cancels in every padded step. Thus all tested differences are zero in this case.

### 8.2. Reduction to the leading graph

For large $n$ write $n=p\,3^{L-m}+u$ with $0\le u<3^{L-m}$. The leading block $q$ of $Tn$ belongs to $\mathcal Q(p)$ and
$$
               L(Tn)-L(n)=e(n)-d(p).
$$
Indeed for $p<2H$ the scaled leading interval for the image is $[3p/2,3(p+1)/2)$, and for $p\ge2H$ it is $[p/2,(p+1)/2)$. The $+1$ in the odd numerator cannot reach the open right endpoint, since the input is an integer at least one below the upper edge. Conversely each listed successor occupies a subinterval of positive width. At every sufficiently large length one can choose either parity in that subinterval with the prescribed $m$ low zeros or twos, by taking the appropriate residue modulo $2\cdot3^m$.

Suppose (7) holds even just on all sufficiently large padded steps. Its right side is bounded, so (8) applies. For every arc $p\to q$ choose the parity $e=d(p)$. Length stays fixed and the low function cancels. We have
$$
                  \psi(q)-\psi(p)\le A-Bd(p).
$$
Summing around a cycle proves necessity. This argument in fact requires $A\ge\max_C B\,\mathrm{mean}_C(d)$ for either sign of $B$.

Conversely suppose this last bound holds. Give departures the new weight $B d(p)-A$ and let $V(p)$ be the maximum weight of a path starting at $p$, including the empty path. There are no positive cycles, so removing repeated vertices suffices to compute this maximum. Then
$$
      V(p)\ge Bd(p)-A+V(q).
$$
The score $-B L+V(p)$ satisfies (7) on **all** sufficiently large inputs. A fee of $-B$ at every centre accounts for length. Exactly one window has one high sentinel and the leading $m$ trits, so it can pay the extra $V(p)$. This also gives the upper and lower bounds on the odd fraction of every sufficiently large balanced family by summing around its steps. The construction need not be bounded below.

### 8.3. Attainment on a single cycle

Fix a simple cycle $C$. Restrict the padded tests to steps whose leading $m$-trit arc is on $C$. Both parity choices remain available on every such arc. We show that **every** weakly decreasing score on this restricted set is flat on all the restricted steps. This needs a check because §8.1 initially used an unrestricted leading block.

First, §2 still works. Fix one allowed arc $p\to q$ and use the even step $2x\to x$. Instead of fixing just two leading trits of $x$, reserve a fixed number of leading trits forcing $2x$ to have prefix $p$ and $x$ prefix $q$. The open interval for that arc contains an entire ternary cylinder of this kind, since division by two on real mantissas is continuous away from the fixed length boundary. The middle cycles, zero filling and low zeros remain free. An extra digit at the top of $2x$ may or may not occur, which changes only the bounded number of exceptional windows in the normalized limit. Thus the argument through (2) applies.

Next, at each positive degree $d$ write the resulting identity for the restricted prefixes as
$$
         F=c L^{d+1}+ L^d\Psi(p)+F_{<d}.
$$
The form of the end terms is as in §8.1. For each arc $p\to q$ choose an even integer $w=2v$ in the interior of its scaling interval so that $w$ and $v$ have these prefixes with their mantissas off the boundaries. This is possible by scaling an open interval by a sufficiently large power of 3. Use the two single steps
$$
  3^M w\ \longrightarrow\ 3^M v,\qquad
  3^M w-1\ \longrightarrow\ 3^{M+1} v-1.
$$
For all large $M$ both steps have the prescribed arc. The long common low block within each step is all zeros or all twos. The contribution of $F_{<d}$ to the difference is $O(M^{d-1})$. Divide by $M^d$ and take the limit. For both $e=0,1$ we obtain
$$
 (d+1)c\big(d(p)-e\big)+\Psi(p)-\Psi(q)\ge0. \tag{9}
$$
Each cycle meets both halves of the vertex set. Below $2H$ its vertices strictly increase, since $H\ge3$, and at or above $2H$ they strictly decrease. Summing (9) around $C$ first with $e=0$ and then with $e=1$ forces $c=0$. Then $\Psi$ is constant on $C$, which is all we need. Absorb its constant multiple of $L^d$ into an ordinary position polynomial of degree $d-1$ as in §4. This new lower-degree formula agrees on every endpoint being tested. It need not agree on other leading blocks.

At degree zero use (8) on $C$. The low terms agree within each step, so (9) with $d=0$ is now exact. Again the slope vanishes and the leading term is constant on $C$. This proves the flatness assertion.

Take the finite vector of all window counts and position moments through degree $D$ on these steps. By the same sphere and rational separation argument as in §6, the differences admit a nonempty finite positive integer balance. The high sentinel window with exactly one sentinel records the leading block. Its counts force equal flow in and out of every vertex, so the total weight is the same on each arc of this simple cycle. The sum of all window counts is $L$. Balancing it and using $L(Tn)-L(n)=e(n)-d(p)$ proves that the weighted odd fraction is the cycle mean.

Both inequalities $\lambda_-<\theta<\lambda_+$ are strict. For example use the even paths from §4 with $b=0$ and the same top prefix at both ends. They project to closed walks whose mean of $d$ is $j/t$. The two small rotations of opposite signs used in §7 give means on opposite sides of $\theta$. A closed walk decomposes into simple cycles, so the two extremal cycles suffice.

Finally write each tested start as $E_{e,m}(x)$. For padding $m+j$ in place of $m$, the windows at old centres $i\ge r$ are exactly the windows at new centres $i+j$. The old centres below $r$ and the new ones below $r+j$ see only the common low padding and low sentinel. They cancel within each step. Expanding $(i+j)^u$ by the binomial theorem proves balance for every $j\ge0$ with identical weights. Since parity is unchanged and the inputs tend to infinity, a single such list works above every floor.

For width five the graph gives $\lambda_+=7/11$, also proved as the exact threshold by the bundled Lean theorem `TernaryReturn.WidthFive.sharp`. For width seven it gives $\lambda_+=12/19$. The accompanying checker verifies the finite graph bounds with integer potentials and cycles. The arbitrary-width argument is a mathematical proof.
