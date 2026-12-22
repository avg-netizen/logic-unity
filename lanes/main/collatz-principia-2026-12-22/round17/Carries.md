# Exact balances at a single length, with carries at every position

22 December 2026 · Mathematical proof and an executable integer construction

## What this rules out

[Principia Round 17](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-17-output.md) asks for a rank on a ternary word with an implicit leading 1. Its return map $R$ takes one or two steps of shortcut Collatz, $Tn=n/2$ for even $n$ and $Tn=(3n+1)/2$ for odd $n$. A direct way to add carry information to a window score is to read the residue of the **entire prefix above the window**, at every position. The residue modulo 2 is exactly the incoming division carry. Modulo $2^c$ one can read the incoming carries for $c$ successive divisions by two.

Such observations do not suffice for a strictly decreasing additive score with polynomial position weights of bounded degree. This holds even if **a completely different set of coefficients is chosen at every length**, plus an arbitrary joint lookup on the two ends and the final residue. For each sufficiently large length the construction gives genuine steps at that one length whose features cancel exactly, with positive integer weights. The assertion applies to the return itself and to $T$. It also yields the sharp price per odd departure in this larger class.

This leaves open nonlinear processing of the entire carry trace, unbounded carry depth and arbitrary position dependence. A general function of the trace can recover the input.

## 1. Statement

Write the full numeral of $n$ in base three with length $L$, including the leading digit. Number positions **from the units end**, starting at zero. Fix integers
$$
        k,Q\ge1,\qquad m\ge\max(2,k-1),\qquad D\ge0.
$$
Use these observations
$$
 p=\lfloor n/3^{L-m}\rfloor,\quad b=n\bmod Q3^m,\quad
 w_i=\lfloor n/3^i\rfloor\bmod Q3^k\quad(0\le i\le L-k).
$$
Here $w_i$ gives $k$ trits and the prefix residue modulo $Q$ above them, packed into one integer. Similarly $b$ supplies all the low trits and residues through position $m$. Allow any score
$$
       F(n)=H_L(p,b)+\sum_{i=0}^{L-k}\sum_{j=0}^{D}
                         c_{L,w_i,j}\,i^j .             \tag{1}
$$
The tables are real and arbitrary. We use $0^0=1$. Centred windows with distinct end sentinels fit by shifting indices, with partial windows paid at the boundaries. The free word in Round 17 can be used in place of the full numeral by a change at the top and a length shift. Taking common larger parameters and a common multiple of the moduli handles finite lists of these scores. When increasing $k$, windows lost at the upper end are included in the boundary table by increasing $m$ if necessary.

Write $S=T$ or $S=R$ on the section of integers with leading trit 1. Denote by $\ell(n)$ and $o(n)$ the number of shortcut departures in the step and the number that are odd.

**Theorem.** For every sufficiently large $L$ there exist positive integer weights on finitely many genuine $S$ steps, all with $L(n)=L(Sn)=L$ and $3\nmid n$, such that
$$
         \sum_n \lambda_n F(n)=\sum_n\lambda_n F(Sn)       \tag{2}
$$
simultaneously for all scores (1). The fraction $\sum\lambda_n o(n)/\sum\lambda_n\ell(n)$ may be prescribed to equal the ratio of **any cycle** of the leading graph in §2. Its extrema $\lambda_-<\log_3 2<\lambda_+$ are sharp.

In particular there is no eventual strict decrease, even in a finite lexicographic list of these scores. On a common balance the first weakly decreasing coordinate must be flat on every row, then the second, and so on. The same argument works if the number of coordinates can vary with $L$, provided they use the common observations. Even a lower bound on the proposed score is unnecessary.

For any $B\ge0$ a score of (1) satisfying
$$
             F(Sn)-F(n)\le A\ell(n)-B o(n)               \tag{3}
$$
on every sufficiently large step exists precisely when $A\ge B\lambda_+$. For $B<0$ replace $\lambda_+$ by $\lambda_-$. Here feasibility concerns the inequality alone.

## 2. The leading graph

Let $H=3^{m-1}$. Use $H\le p<3H$ for $T$ and $H\le p<2H$ for $R$. Put $d(p)=\mathbf1_{p<2H}$, and let $\ell(p)=1$ except that $\ell(p)=2$ for $R$ when $3p\ge4H$. Draw an arc to every integer $q$ with
$$
    [q,q+1)\ \cap\
    \left[3^{d(p)}p/2^{\ell(p)},\,3^{d(p)}(p+1)/2^{\ell(p)}\right)
    \quad\text{of positive length}.                      \tag{4}
$$
A cycle has ratio $\sum d/\sum\ell$. These leading graphs have the same cycle ratios for $T$ and $R$. The latter just skips the leading-2 vertices of the former. For the two-step case the first successors are $\lfloor3p/2\rfloor$ and $\lfloor3p/2\rfloor+1$, followed by division by two rounded down. The resulting set equals (4), as is seen by taking the lower and upper integer endpoints. Every leading-2 vertex goes to leading 1.

For a given parity word of length $\ell\le2$ the shortcut composition is $(3^o n+c)/2^\ell$ with $0\le c<3^o$. This follows directly from the one-step branches, with $(o,c)=(0,0),(1,1),(1,2),(2,5)$ for the four two-step words. At large inputs the leading block of the image therefore follows (4), with
$$
                 L(Sn)-L(n)=o(n)-d(p).                   \tag{5}
$$
The small additive correction cannot cross the open upper edge because the input is an integer at least one below that edge. The one- or two-step description follows by applying the branches to prefixes 10 versus 11 or 12.

For either sign of $B$, necessity in (3) follows by summing over (2). Conversely if all cycles have $\sum(Bd-A\ell)\le0$, let $V(p)$ be the maximum total of $Bd-A\ell$ over all paths from $p$ including the empty path. Deleting repeated-vertex subpaths makes the maximum finite. Now $V(p)\ge Bd(p)-A\ell(p)+V(q)$ on every arc. The score $-B L+V(p)$ works by (5). If $B>0$ this score is unbounded below. These scores also bound all balanced fractions at sufficiently large inputs.

To see the strict inequalities about $\theta=\log_3 2$, take a positive integer $x$ with phase $\{\log_3 x\}$ in the interior of one prescribed leading-1 block. Choose $t$ so the phases of $x$ and $2^t x$ belong to the same block. The $t$ halvings of $2^t x$ project to a closed walk with $\sum d=L(2^t x)-L(x)$. The difference $\sum d-t\theta$ has either sign for appropriate $t$ by taking the rotation by $t\theta$ small in either direction. Such rotations exist by irrationality and the pigeonhole principle. Scale $x$ by powers of three as needed. Closed walks split into cycles.

The extremal cycles can be found by always choosing, respectively, the smallest successor for the **upper** ratio and the largest for the lower. For $T$ lift the ordered vertices to pairs $(j,p)$ in lexicographic order, $j\in\mathbb Z$. A step goes to $(j-d(p),q)$. Each of the two extreme successor functions is nondecreasing, including across $2H$ and between consecutive copies of the ordered interval. At the latter join, $(3H-1)/2=\lfloor 3H/2\rfloor$. Iterating the two functions bounds every walk from the same vertex. Starting the extremal walks one copy lower and one higher bounds walks from every initial vertex. The long-run decreases in the first coordinate therefore give the extremal means. For $R$, skip the leading-2 vertices. The code additionally checks an integer potential on every arc.

## 3. Lift ordinary circulations to the multiplication graph

Put $K=Q3^{k-1}$, $N=3K$, $V=2K$. Ordinary windows are edges $i\in[0,N)$ from $i\bmod K$ to $\lfloor i/3\rfloor$. Their source and target are consecutive prefix residues of the actual numeral at modulus $K$. The multiplication graph has edges $z\in[0,2N)$ from $z\bmod V$ to $\lfloor z/3\rfloor$, with projection
$$
                   f_z=\mathbf e_{z\bmod N}-\mathbf e_{\lfloor z/2\rfloor}.
$$
A path records the digits of a number $Y$ and of $Y/2$ at corresponding positions. The graphs are strongly connected. In the second graph a path of $s$ edges with input trits $d_i$ uses $z_i=v_i+Vd_i$, $v_{i+1}=\lfloor z_i/3\rfloor$. From $v$ to $w$ choose $3^s\ge V$ and use the low-first digits of $\lceil(w3^s-v)/V\rceil$. This number lies in $[0,3^s)$ and the final vertex is the floor of $(v+V\sum d_i3^i)/3^s$.

**Lift.** Every signed zero-total circulation $a$ on ordinary edges is the projection of a signed circulation $g$ on the multiplication graph. Rational data give rational answers, linearly in $a$.

For an array $u$ indexed modulo $n$, put $(B_n u)_i=2u_i-u_{2i}-u_{2i+1}$ with cyclic subscripts. Its image has total zero. Its kernel consists of constants, since from a maximum both children must be maxima, and after enough iterations the descendants cover all residues. Solve $B_N u=a$ fixing one additive constant, and put $g_z=u_{z\bmod N}$. This gives the desired projection. If $\partial$ is outgoing minus incoming mass, the imbalance of $g$ at $v$ is $(\partial u)_{v\bmod K}$ by listing the three incoming and outgoing edges. Projecting these imbalances gives $0=\partial a=B_K(\partial u)$. Since $\partial u$ has total zero, $g$ is a circulation. See [the integer implementation](Construction.md#the-integer-lift) for the removal of denominators.

## 4. Fix a cycle and realize its boundaries

Choose a leading cycle. Use $o=d(p)$ on every arc. For a two-step arc choose the parity word odd, even. These choices ensure equal lengths by (5). There is at least one arc of duration one, since the two-step arcs strictly decrease $p$.

The low label $b=n\bmod M$ with $M=Q3^m$ must advance compatibly around the cycle. Write $M=2^a u$ with $u$ odd. On residues modulo $u$ the prescribed branch $e$ acts as $(3^e x+e)/2$ using the inverse of 2. Each branch preserves being prime to 3. The composite around the cycle has a periodic orbit on this finite set. Repeat the leading cycle accordingly. For the binary part, any $a$ successive parities determine one residue modulo $2^a$, by reading backwards with $x=(2y-e)/3^e$ modulo the successive powers of two. Use the periodic extension of the chosen parities. At each arc choose a positive $\beta$ in the specified odd-modulus class realizing the next $a+\ell$ parities by the Chinese remainder theorem. With $\beta'=T^\ell\beta$, its label modulo $M$ is precisely the next prescribed one.

For each arc $p\to q$ choose a multiple $h$ of $Q$ such that $A=2^\ell h$ and $A'=3^o h$ have a common length $t$ and leading blocks $p,q$, respectively. The open overlap in (4) scaled by $3^{t-m}$ permits such a choice for every sufficiently large $t$. Use the same $t$ throughout. A baseline row of length $L$ is
$$
     n=A3^{L-t}+\beta,\qquad Sn=A'3^{L-t}+\beta'.
$$
It is a genuine step. All boundary labels match around the cycle. The interior consists of zeros once a fixed number of positions near the ends are omitted, **also for the prefix residues**, since both top integers are multiples of $Q$.

Pick one duration-one arc as root. There we may insert, in the zero region above the low constant, a block $Y$ divisible by $2K$ in the source, and $Y/2$ shifted up $o$ positions in the target. Indeed the additions are $3^j Y$ and $3^{j+o}Y/2$ for $j\ge m$ safely between the ends. This preserves parity and both boundary labels. The block comes from any closed walk at vertex 0 of the multiplication graph. Take its trits in order from the units end to be $z\bmod3$ on each edge. Reading backwards from the terminal vertex 0 shows $\lfloor Y/3^i\rfloor\bmod 2N=z_i$, by $z_i=3v_{i+1}+(z_i\bmod3)$. In particular $2K\mid Y$. The modifications of the count vector are exactly $\sum f_z$. Before the block the added prefixes vanish modulo $N$ because of the extra factor of 3, and after the block they vanish entirely. The zero windows displaced by the two equal-size blocks cancel in counts. One may concatenate several loops and fill unused positions by zeros.

## 5. A finite list of blocks with signed corrections

For each multiplication vertex $v$ choose paths $P_v$ from 0 to $v$ and $R_v$ back to 0. Take one block per vertex, $P_vR_v$, and one per edge, $P_{s(z)}zR_{t(z)}$, where $s,t$ are source and target. Add one more block so the sum of all projected counts is zero. To do this, subtract the aggregate edge use from a large uniform integer circulation on the multiplication graph, leaving every edge positive. The remainder is a balanced, connected, directed multigraph and has an Euler circuit at 0. Use that circuit. The projection of a uniform flow is zero because each ordinary edge occurs twice on either side. Pad shorter blocks by zero loops to a common length $B_0$.

Let $C_i$ be the count change of block $i$. Thus $\sum_i C_i=0$. For any zero-total circulation $a$ on ordinary edges we can solve
$$
               \sum_i c_i C_i=a,\qquad \sum_i c_i=0         \tag{6}
$$
rationally for rational $a$. Use the lift from §3. Give the edge blocks coefficients $g_z$, the vertex blocks minus the total outgoing mass of $g$ there, and the extra block zero. Both sets of connectors cancel by conservation. This fixed linear right inverse has finite norm for fixed $k,Q$.

## 6. Killing all position moments at the same length

Choose a fixed low offset $Z\ge m$ large enough for every $\beta,\beta'$ to fit below it. For large $L$, let
$$
 h_0=\left\lfloor\frac{L-t-Z-k-1}{(D+1)B_0}\right\rfloor,
                  \qquad J=h_0 B_0 .
$$
For every block $i$ and each $s=0,\ldots,D$ put a row of weight one on the root arc, inserting $h_0$ consecutive copies of block $i$ starting at $Z+sJ$. Put the same **total** weight on each other arc using just its baseline row. The extra space allows for the target shift and protects the top windows. There are only finitely many row types, independently of $L$.

We adjust the weights so that every integer moment from 0 to $D$ agrees. Boundaries remain balanced throughout. Suppose all orders below $d$ already agree, and let $a$ be the current aggregate source-minus-target vector of order $d$. It is a zero-total circulation. To check this, write $v_i$ for the ordinary graph vertices along a numeral and $I=L-k$. The boundary of its moment vector is
$$
 0^d \mathbf e_{v_0} - I^d \mathbf e_{v_{I+1}}
   +\sum_{i=1}^I (i^d-(i-1)^d)\mathbf e_{v_i}.
$$
Both endpoint distributions agree by the boundary labels. The interior polynomial has degree below $d$ and vanishes for $d=0$. Extend its sum to $i=0$ using the matching initial vertices, then apply the lower moment identities on the outgoing edges. Total mass is zero because the two lengths agree row by row.

Use (6) for $-a$, and for $s\le d$ add to the weight of row $(i,s)$
$$
                   \frac{(-1)^{d-s}\binom ds c_i}{h_0\,d!\,J^d}.       \tag{7}
$$
The sum over $i$ is zero at each offset. In the moment of order $u$, the modification due to the repeated block is a polynomial in $s$ of degree at most $u$ with coefficient $h_0 J^u C_i$ at $s^u$. This follows by translating all affected centres, including the displaced zero windows. The $d$th finite difference annihilates orders below $d$ and contributes $h_0\,d!\,J^d C_i$ at order $d$. So (7) corrects exactly the required moment.

**Positivity.** With the initial unit weights, the aggregate of order $d$ is $O(L^d)$. Baseline rows have only boundedly many noncancelling positions. At each copy and offset the top translation term cancels by $\sum_i C_i=0$. For $d\ge1$ the remaining contribution is $O(L^{d-1})$ per copy, and there are $O(L)$ copies. For $d=0$ the block contribution is zero. Earlier weight changes of order $O(1/L)$ per row preserve this estimate, since an individual moment has size $O(L^{d+1})$. The right inverse in (6) has fixed norm, so $c_i=O(L^d)$. As $h_0,J$ are both of order $L$, (7) is $O(1/L)$. Induction through the fixed number of orders proves positivity for all sufficiently large $L$.

Clear denominators. These are the desired positive integer weights. The root still has the same total weight as every other arc. Thus the ratio is exactly the prescribed cycle ratio, proving the theorem.

## 7. Replay and scope

Run `python3 fixed.py --emit /tmp/carry.json` and `python3 verify_fixed.py /tmp/carry.json`. The generator chooses a sufficiently long common length by doubling the repetition count until all intermediate weights are positive. It clears denominators at each stage. The verifier uses the actual digits of the blocks and a separate top-down residue scan. It divides each repeated block exactly, checks the shortcut branches, and sums powers over arithmetic progressions. It infers the all-zero bin from equality of the lengths. Row weights are hexadecimal integers. The default case uses 195 rows at length 7,151,629 for $R$, with $k=m=2$, $Q=4$, $D=1$, and ratio $2/3$. The size reflects the choice of simple construction. No minimality is implied.

For an additional application, the normalized weight $U$ in [Principia's summable-weight route](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=routes) must satisfy
$$
             \log U(Tn)-\log U(n)>\alpha(e(n)\log 3-\log 2).
$$
The upper balance contradicts this for $\alpha>0$ if $\log U$ has form (1). A different [matrix argument](Weights.md) applies to sum-product readers and allows approximation error.

This proof uses only same-length steps. The [polynomial rigidity argument](Windows.md) gives a different statement, including a bounded arbitrary correction under uniform drift and the freedom to force prescribed steps into a balance. [Uniform padding](Construction.md) deals with the original centred score on $T$ and supplies a single reusable list of bases at each width. None of the balances asserts an actual cycle of integers.

## 8. The effect of a bounded correction or a lower bound

The construction also separates three notions of feasibility. For $B\ge0$ the following are the **exact** conditions for (3) above a sufficiently large floor. Let $\theta=\log_3 2$.

| Requirement on the score used in (3) | Necessary and sufficient |
| --- | --- |
| Formula (1) | $A\ge B\lambda_+$ |
| Formula (1) plus any bounded function | $A\ge B\theta$ |
| A lower bound on the score, in either of these two classes | $A\ge B$ |

The same cutoffs apply to the narrower centred score on $T$ with $m=k-1$ and odd $k\ge3$. For the last two rows the feasible scores below already belong to those narrower classes.

### Bounded oscillation at fixed ends

Suppose $F$ of form (1) satisfies $F(Sn)-F(n)\le C$ for a fixed constant on all large steps. Then
$$
                   F(n)=G_L(p,b)+O(1)                     \tag{8}
$$
uniformly in the input. This will apply after transferring the bounded correction to the right side.

Fix one cycle and the rows of §§4–6. Before clearing denominators the row weights are bounded above and away from zero as $L\to\infty$, with a fixed number of rows. By (2) each individual step difference on these rows is therefore bounded in absolute value. Include the baseline at the root by choosing the two connectors at vertex 0 to consist of zero loops. Its vertex row inserts only zeros. Consequently the change caused by inserting each repeated block at each allowed offset is bounded in the difference of the two scores. The boundary table is unchanged.

At degree $d=D$ take the $d$th finite difference in the offset index $s$, using indices $0,\ldots,d$. By the same translation calculation as in §6, for every block
$$
         h_0\, d!\, J^d\,|\langle c_{L,\cdot,d}, C_i\rangle|=O(1).
$$
The vectors $C_i$ span the fixed space of zero-total circulations by (6). Thus the orthogonal projection of the coefficient vector onto this space is $O(L^{-d-1})$ in norm. Indeed select a basis from the $C_i$ and invert its fixed Gram matrix. Its **entire contribution** to any input score is bounded, since there are at most $L$ terms and $i^d\le L^d$.

The remaining coefficient vector is a constant plus a vertex-potential difference. This is the row space of the total and boundary equations defining the circulation space. The constant gives a length-only payment. Summation by parts for the potential difference gives payments at the first and last vertices, both known from $p,b$, plus an ordinary score of degree at most $d-1$ since $i^d-(i-1)^d$ has that degree. At $d=0$ only endpoints remain. Removing the bounded error preserves bounded step differences on the same rows. Repeat with the same $h_0,J$ and the first $d+1$ offsets at each lower degree. This proves (8).

### A bounded correction

Write the actual score as $G_L(p,b)+\eta(n)$ with $|\eta|\le C'$ by (8). To prove necessity choose arbitrarily large $t$ and integers $o$ with $o-\theta t\to0$, using irrational rotation. Fix any parity word of length $t$ with $o$ ones. As in §4, repeat it $j$ times to close the low residue, where $1\le j\le M$ since the odd part of the modulus is fixed. Choose the binary lift using $jt+a$ prescribed parities, so the low residue agrees at both ends. This specifies an arithmetic progression of inputs.

For fixed $t$ the affine slope on that progression is $(3^o/2^t)^j$, tending to 1 along the choices of $t$. Fix a small open interval strictly inside a single leading-1 block. By taking the length large enough, there are inputs of the progression with mantissa in that interval and with the same top block and length at the end. Indeed the progression spacing and the affine intercept are fixed while scaling the interval by a power of 3. All intermediate inputs can be made arbitrarily large. For $R$ group the path by returns. The total change of the actual score is at least $-2C'$, whereas (3) gives at most $j(At-Bo)$. If $A<B\theta$ this tends to minus infinity.

At equality take the actual score $-B\log_3 n$. Its difference from $-BL$ is bounded and the odd numerator correction has the favorable sign. This proves feasibility.

### A lower bound

If $A<B$, choose a fixed large $t$ with $t(1-\theta)$ close enough to an integer $j\ge1$ to preserve a chosen leading-1 block on some open subinterval, and with $t(A-B)+2C'<-1$. For **every** sufficiently large length $L$ choose a start in that subinterval with $n\equiv-1\bmod M2^t$. Its next $t$ departures are odd and
$$
                     T^t n+1=(3/2)^t(n+1).
$$
Both endpoints have the same top block $p$ and low label $b=-1\bmod M$. The final length is $L+j$. Again the path groups into returns if needed. Hence
$$
            G_{L+j}(p,b)-G_L(p,b)\le t(A-B)+2C'<-1
$$
for all large $L$. Iterating this inequality contradicts a lower bound. The choice of a new start at each length is justified by (8), without claiming that these starts lie on one orbit. For $A\ge B$, the constant score zero works.
