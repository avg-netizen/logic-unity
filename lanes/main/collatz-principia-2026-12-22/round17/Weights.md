# A sharp loss for summable ternary matrix weights under Collatz

22 December 2026 · Mathematical proof for review

## Result and scope

Use $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. Let $w(n)>0$ be summable. Write $a_1\cdots a_L$ for the ternary expansion of $n$, most significant digit first, with no leading zeros. Suppose that for some fixed finite nonnegative real matrices and vectors,
$$
       f(n)=u_{a_1}^{\mathsf T} M_{a_2}\cdots M_{a_L} v,\qquad
       |\log w(n)-\log f(n)|=o(L/\log L) .                  \tag{1}
$$
Here (1) holds uniformly as $n\to\infty$, so in particular the reader is positive on the tail. This permits any polynomial multiplicative error in **digit length**, and even factors $\exp(O(L^{0.99}))$. The dimension is arbitrary. Individual entries, including terminal entries, can be zero. Transposition covers the opposite reading direction.

**Theorem.** Under (1),
$$
       \liminf_{n\to\infty}\frac{w(Tn)}{w(n)}\le\frac23.  \tag{2}
$$
For an exact representation on the tail, the inequality is strict. The constant is optimal, even as a supremum for exact representations.

This addresses a specific meaning of “finite-state” in [Principia's open questions](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes). For the [killed transfer operator of Round 67, Theorem 9.1](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-67-output.md), it rules out a positive summable nonnegative weighted automaton in base three satisfying $w(y)\ge\sum_{Tx=y} w(x)$ for all sufficiently large $y$, since that needs a forward ratio at least 1. The conclusion only uses large inputs, so the finite absorbing set in that theorem has no effect. The same obstruction applies to the [current summable-weight inequality](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=routes)
$$
       w(y)\ \ge\ y^{-\alpha}+\sum_{Tx=y}\rho(x)^\alpha w(x),
       \qquad
       \rho(x)=
       \begin{cases}1&x\text{ even},\\3x/(3x+1)&x\text{ odd}.\end{cases}
$$
Indeed $w(Tx)/w(x)\ge\rho(x)^\alpha\to1$ as a lower bound. If a reader is proposed for $U(x)=x^\alpha w(x)$, multiply its initial and digit weights by $3^{-\alpha}$ per trit. The remaining factor $(3^L/x)^\alpha$ is bounded above and below by positive constants. The theorem again applies.

The proof also works for starts restricted to integers prime to 3, and for the leading-1 return map $R$ of [Round 17](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-17-output.md), with the ratio taken **per shortcut step** (§7). For $T$ the result extends to every odd base (§9). There is no assertion about general finite programs, signed representations, even bases, or the existence of an unrestricted weight.

### Idea

Follow a word with nearly maximal exponential weight growth through many shortcut steps. Long repetitions in that word turn into digits of a rational divided by a high power of two. Every fixed ternary block then occurs frequently. If each strongly connected component of the reader lost a substantial factor on some word, this would force an exponential loss even after just a fixed number of steps. In the remaining case the matrices give two equal-length blocks whose arbitrary concatenations retain maximal growth up to a constant. These provide enough freedom modulo powers of two to force a long odd run. The resulting expansion forces the loss in (2).

The periodic-digit idea is related to the argument in [Principia's fixed-window route](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=routes). A related obstruction for **binary** sum-product readers and rewrite interpretations appears in [rStation 60, v1](https://rstation.ai/problems/collatz/papers/60/v1). The hypotheses here concern a ternary sequence on actual forward steps. The proof below is self-contained.

## 1. Maximal growth and a word that causes loss

We may assume the left side of (2) is positive. Thus for some $b>0$, $w(Tn)\ge b\,w(n)$ eventually. Discard states which cannot be reached with positive weight after a legal first trit or cannot reach a positive terminal entry. This does not change $f$. For a word $X$ let $M_X$ denote its matrix product. Put
$$
        r=\sup_{i,\ |X|>0} ((M_X)_{ii})^{1/|X|}.
$$
It is finite by submultiplicativity of a matrix norm. It is positive because arbitrarily long positive paths in a finite graph contain positive loops. Write $A_d=M_d/r$ for $d=0,1,2$.

Use the maximum row sum norm, with identity of norm 1. Inside each strongly connected component $C$ of the union of the three support graphs, all products of the restricted matrices $A_d^C$ have norm at most some common $K\ge1$. Indeed each pair $i,j$ in a component has a fixed positive return from $j$ to $i$. Appending that return bounds the $ij$ entry of any normalized product by the reciprocal of its return weight, since every nonempty normalized diagonal product is at most 1. A path leaving a component cannot return. A component containing just one vertex with no loop poses no problem.

It follows that the full normalized products have at most polynomial growth. More precisely decompose paths by the components visited, the places of the transitions between them, and the states at each such transition. There are polynomially many choices in the word length, with a bounded number of transition factors and bounded products within components. Hence for fixed constants $C_0,h$,
$$
             f(n)\le C_0 (1+L)^h r^L .                    \tag{3}
$$

Suppose in every component the infimum of the norms of its restricted products is zero. For each choose a word of norm at most $1/(2K^3)$ on that component. Concatenate these words into a single nonempty word $D$. The factors before and after the designated word have norm at most $K$ each on that component. Thus $D$ has norm at most $1/(2K)$ on **each** component. In one component, $j$ disjoint copies of $D$ bound the norm by $K2^{-j}$ by splitting at their endpoints. In the path decomposition, a bounded number of copies can meet component changes or the initial trit. Consequently if the numeral contains $J$ disjoint copies of $D$, then after enlarging the constants
$$
             f(n)\le C_0(1+L)^h r^L\,2^{-J}.             \tag{4}
$$

## 2. Repetitions under division by powers of two

For a fixed positive rational $z$ with reduced denominator prime to 3, the repeating ternary fractional digits of $z/2^t$ have asymptotically uniform frequencies for every fixed block as $t\to\infty$. Here frequencies are measured over a period, allowing the block to cross its end.

Indeed for large $t$ the reduced denominator is $d=2^v a$ with $a$ fixed, prime to 6, and $v\to\infty$. The remainders in long division are the reduced numerator times successive powers of 3 modulo $d$, represented in $[0,d)$. Choose an even positive $E$ with $3^E\equiv1\bmod a$. Put $s=v_2(3^E-1)\ge3$. For $v>s$, $3^E$ generates the subgroup $1\bmod 2^s$ modulo $2^v$. Squaring increases the valuation of its difference from 1 by exactly one, giving order $2^{v-s}$. Along each class of positions modulo $E$ the remainders therefore traverse one residue class modulo $a2^s$ in $[0,d)$ uniformly, by the Chinese remainder theorem. A specified block of $l$ trits corresponds to an interval of length $d/3^l$ in this range, so its frequency tends to $3^{-l}$.

Choose a nonempty word $X$ with $(M_X)_{ii}^{1/|X|}>r e^{-\epsilon}$ for some $i$, with $\epsilon>0$ to be chosen. Use fixed legal prefix $P$ and suffix $S$ reaching and leaving that state with positive weight. The numbers $n_j$ with digits $P X^j S$ have lengths $L_j\to\infty$ and
$$
            f(n_j)\ge c_\epsilon (r e^{-\epsilon})^{L_j}.
$$
Writing $[W]$ for the ternary value of a word,
$$
 n_j=3^{j|X|+|S|}z+c,\qquad
 z=[P]+\frac{[X]}{3^{|X|}-1}>0
$$
with fixed rational $c$. For fixed $t$,
$$
 T^t n_j=\frac{3^{o_j}n_j+c_{j,t}}{2^t},
 \quad 0\le o_j\le t,\quad |c_{j,t}|=O_t(1).
$$
Thus its numeral has length $L_j+O_t(1)$ and, apart from $O_t(1)$ digits, reads a long segment of the periodic expansion of $z/2^t$, for $t$ sufficiently large. To check the rounding here, the main term is a shift of $z/2^t$ by $j|X|+|S|+o_j$ trits. Its reduced denominator $d>1$ is prime to 3. At every cut leaving a nonnegative power of 3 multiplying $z/2^t$, the scaled main term is at distance at least $1/d$ from an integer. Omitting a fixed number of low digits makes the scaled error less than $1/d$.

If (4) held, put $l=|D|$ and choose $\epsilon<(\log 2)/(4l3^l)$ **before** selecting $X$. Now fix $t$ large enough that the periodic frequency of $D$ exceeds $1/(2\cdot 3^l)$. Greedy selection gives at least $L_j/(3l3^l)$ disjoint copies in $T^t n_j$ for large $j$. But $w(T^t n_j)\ge b^t w(n_j)$ since all $t$ departures tend to infinity. Taking logs, using (1) and (4), and dividing by $L_j$ contradicts the choice of $\epsilon$. The argument first fixes $t$ and then lets $j$ grow.

There must therefore be a component on which **all** normalized products have norm bounded above and bounded away from zero.

## 3. The growth rate of the surviving component

On this component write $B_X=A_X^C$. For each word $Y$ of length $j$, at least one entry of $B_Y$ is bounded below by a uniform positive constant. Complete that entry by one of a fixed finite collection of legal prefixes and suffixes, using the trimming in §1. The resulting integer has length $j+O(1)$ and $f(n)\ge c r^j$ with a uniform $c>0$. Every resulting numeral accounts for at most a fixed number of the $3^j$ choices of $Y$, since its two added words have bounded lengths.

Summability and (1) imply $3r\le1$ by summing over these numerals. If $w=f$ eventually, they imply $3r<1$ since even at equality the sum over lengths $j+O(1)$ would be bounded below away from zero.

## 4. Two interchangeable blocks

We need a fixed entrance and exit for many words at once. Let $\mathcal S$ be the closure of the restricted normalized products $B_X$, including the identity. It is a compact semigroup of nonnegative matrices, bounded by $K$ and excluding zero. We show there are distinct words $U,V$ of the same positive length, a fixed legal prefix $P$ and a fixed suffix $S$ such that
$$
           f([P Y S])\ge c r^{|P Y S|}\quad
           \text{for every concatenation }Y\text{ of }U,V. \tag{5}
$$

Take a matrix $A$ of minimum rank $s\ge1$ in $\mathcal S$. There is an idempotent $E\in\mathcal S$ of that rank. Indeed $A^2$ has the same rank, so the image and kernel of $A$ are complementary and $A$ is invertible on its image. Some increasing subsequence of positive powers converges. Its limit has rank $s$, kills the kernel and maps onto the image, so is invertible on the image. Taking differences of consecutive exponents in this subsequence gives powers tending to the identity on the image and zero on the kernel.

The compact set $E\mathcal S E$ acts as a group on $V_E=\mathrm{im}\,E$. Each element has rank $s$ and kills $\ker E$, hence restricts to an invertible map. The same consecutive-difference argument gives powers tending to the identity there. Powers with exponents one smaller give inverses, with $E$ used for exponent zero. The action is faithful since every matrix is zero on $\ker E$.

This group is finite. It preserves the pointed cone
$$
 V_E\cap\mathbb R_{\ge0}^{\dim C}=E\mathbb R_{\ge0}^{\dim C}
$$
in both directions by nonnegativity. The cone is generated by finitely many columns of $E$ and spans $V_E$. Its extreme rays are finite in number and span the space, as one can see by intersecting it with the hyperplane of coordinate sum 1 and taking the vertices of the resulting polytope. A group element fixing the rays acts on each by a positive scalar. Bounded positive and negative powers force that scalar to be 1. Thus permutation of the rays determines the element.

There are two distinct equal-length words with products as close to $E$ as desired. Approximate $E$ by a product $B_H$. Take $U=(H0H)^a$ and $V=(H1H)^a$ where $a$ is a common multiple of the orders of $E B_0 E$ and $E B_1 E$ in the finite group. For sufficiently accurate approximation and either block $Z=U,V$,
$$
         E B_Y B_Z E = E B_Y E
$$
for **every** word $Y$. The two sides belong to a finite set and their distance is at most $K^3\|B_Z-E\|$. Choose this smaller than the separation of distinct elements if the group is nontrivial. Induction gives $E B_Y E=E$ for all block concatenations.

Finally choose a fixed product $B_{H'}$ close enough to $E$ that $B_{H'} B_Y B_{H'}$ retains at least half of one fixed positive entry of $E$, uniformly over those concatenations. This follows by the same uniform norm bound. Attach fixed paths into and out of that entry and include the two copies of $H'$ in the prefix and suffix. Nonnegativity gives (5).

## 5. Steering the low binary digits

For fixed odd $q\ge3$ and all large $t$, subset sums of
$$
                  1,q,\ldots,q^{J-1}\pmod {2^t}
$$
cover every residue for $J=t h$, where $h=\lceil C_q \log(t+2)\rceil$ and $C_q$ is a sufficiently large constant. Here are details of the length estimate.

Choose the summands independently with probability $1/2$. For the first $t$ summands the modulus of the Fourier coefficient at $a\bmod 2^t$ is
$$
              F(a)=\prod_{j=0}^{t-1}|\cos(\pi a q^j/2^t)|.
$$
Let $x_j$ be the representative of $a q^j/2^t$ modulo one in $[-1/2,1/2)$. Write $q x_j=x_{j+1}+d_j$. Each integer $d_j$ lies between $-(q-1)/2$ and $(q-1)/2$. If $d_j\ne0$, then $|x_j|\ge1/(2q)$ and this factor is at most $\delta=\cos(\pi/(2q))<1$.

The string $d_0,\ldots,d_{t-1}$ determines $a$. Two equal strings would give $x_t-x'_t=q^t(x_0-x'_0)$ with absolute value below 1. Distinct starting points are at least $2^{-t}$ apart, so this is impossible. The zero string belongs to zero alone. Summing over all possible nonzero strings therefore bounds
$$
        \sum_{a\ne0} F(a)^h
                \le (1+(q-1)\delta^h)^t-1 <1
$$
for large enough $C_q$ and $t$.

The full coefficient modulus is $\prod_{b=0}^{h-1} F(q^{bt}a)$. Its sum over nonzero $a$ is at most the preceding sum by Hölder's inequality, since multiplication by $q^{bt}$ permutes those residues. Equivalently apply the arithmetic-geometric mean inequality to the $h$th powers of the factors before summing. Expanding the indicator of any residue by the finite geometric sum now gives positive probability for that residue. This proves coverage.

Apply this with $q=3^{|U|}$ to (5). For $J$ blocks, the represented numbers are
$$
         n_0 + \Delta\sum_{j=0}^{J-1} \epsilon_j q^j,
         \qquad \Delta=3^{|S|}([V]-[U])\ne0,\quad
         \epsilon_j\in\{0,1\}.
$$
The integer $n_0$ uses all $U$ blocks. Set $a=v_2(\Delta)$. We obtain every residue modulo $2^{a+t}$ congruent to $n_0\bmod 2^a$. The first $a$ shortcut parities are fixed in this class. As $n$ changes by $2^a h$, $T^a n$ changes by $3^o h$ with $o$ the fixed number of odd departures. This follows by induction on the $a$ steps. Consequently we can choose a number in (5) with
$$
                   T^a n\equiv-1\pmod {2^t}.
$$
Its next $t$ departures are odd. This argument allows a forced initial parity pattern of any fixed length.

## 6. The loss and its sharpness

Take those inputs as $t\to\infty$. Their lengths $L$ are of order $t\log t$. For $y=T^{a+t} n$,
$$
 y+1=(3/2)^t(T^a n+1),\qquad
 L(y)-L=(1-\log_3 2)t+O(1).
$$
All departures tend to infinity uniformly. By (1), (3) and (5),
$$
       \log\frac{w(y)}{w(n)}
         \le (1-\log_3 2)t\log r + o(t).
$$
Indeed $L/\log L=O(t)$ for both lengths, and the polynomial in (3) costs only $O(\log t)$ in the logarithm. The minimum single-step ratio along this path is at most its geometric mean. Hence the liminf is at most
$$
                    r^{1-\log_3 2}\le 2/3
$$
with strict inequality for exact representations by §3.

The sequence $1/(n L(n)^2)$ is summable, satisfies (1) with $f(n)=3^{-L(n)}$, and has liminf $2/3$. For exact readers take $s>1$ and approximate $n^{-s}$ by replacing $n$ by its leading $m$ trits followed by zeros. Keep the short inputs exact. This is an exact nonnegative matrix reader. Store the first $m$ digits, use the inverse $s$-power of that stored integer at the terminal, and pay $3^{-s}$ for each later trit. The ratio to $n^{-s}$ lies between 1 and $(1+3^{1-m})^s$. Thus the liminf is at least $(2/3)^s/(1+3^{1-m})^s$. Let $m\to\infty$ and $s\downarrow1$.

## 7. Restrictions of the domain

The result holds if the hypotheses and liminf are restricted to positive integers prime to 3. In the reader, enforce this regular language by remembering the last trit and assigning zero terminal weight when it is 0. Trim after imposing that condition. All constructed positive words are in the domain and $T$ preserves it.

It also holds on the leading-1 section, with or without that restriction. Use the quantity
$$
                  \left(\frac{w(Rn)}{w(n)}\right)^{1/\ell(n)}
$$
where $\ell(n)\in\{1,2\}$ is the number of shortcuts until the next section point. Restrict legal prefixes to leading 1. A start in the section begins with 10, 11 or 12 at large lengths. In the first case $T$ returns immediately and in the other two it visits leading 2 and then leading 1. Thus for the comparison in §2 run until the first return point at or beyond time $t$, either $t$ or $t+1$. Both exponents have the required frequency once $t$ is large. In §6 use the first return point at or beyond time $a+t$. The extra step changes length by at most one. Taking the geometric mean per shortcut gives the same bound.

The optimality examples restrict as well. For the all-odd two-step case take arbitrarily large $n$ starting with 11 or 12 and $n\equiv-1\bmod 4$, also prime to 3 if required. Then $T^2n/n\to(3/2)^2$. This gives the same limiting constant per shortcut.

## 8. A second direction and strict ranks

**No summability assumption here.** If $w$ is eventually positive and satisfies (1), then
$$
 \liminf_{n\to\infty}\frac{w(Tn)}{w(n)}
          \le \min\{r^{1-\log_3 2},\,r^{-\log_3 2}\}\le 1 .       \tag{6}
$$
This includes the per-shortcut and domain variants in §7. If the liminf is zero, the assertion holds immediately. Otherwise §§1–2 and 4–6 require no summability to get the first bound in (6). For the second, steer $T^a n$ to $0\bmod 2^t$ in §5. The following $t$ halvings give $L(y)-L=-(\log_3 2)t+O(1)$. The argument with the same rate $r$ now gives the other bound.

In particular no such reader grows by a uniform factor greater than one on every sufficiently large forward step. The [finite-state rank corollary](FiniteRanks.md) uses both directions of (6). This avoids any assumption that the candidate score is bounded below.

## 9. The shortcut result in every odd base

For $T$ replace ternary by any fixed odd base $g\ge3$, including when inputs are restricted to units modulo 3. No change to the constant $2/3$ is needed. In detail,

* Use $g$ digit matrices. In the periodic-word test the rational $z$ now has denominator prime to $g$. The large repeating part of $T^t n_j$ comes from $3^{o_j}z/2^t$ in base $g$. Multiplication by $3^{o_j}$ preserves the power of 2 in the denominator. Its remaining odd part is a divisor of the fixed odd part of the denominator of $z$. The size of the integer part is bounded for fixed $t$.
* Take one even $E$ such that $g^E$ equals 1 modulo that fixed odd part. Now $v_2(g^E-1)\ge3$, and the same squaring and remainder argument gives limiting frequency $g^{-l}$ for a block of length $l$, uniformly in $0\le o_j\le t$. The mesh bound uses only the finite set of possible odd parts. Thus §2 applies even though the odd branches need not correspond to digit shifts.
* Counting completions in §3 gives $r\le1/g$, strictly for exact readers. The two-block step uses $q=g^{|U|}$ and $\Delta=g^{|S|}([V]-[U])$, so §5 applies. For expansion and contraction the exponents in (6) become $\log_g(3/2)$ and $-\log_g 2$. In particular $(1/g)^{\log_g(3/2)}=2/3$. The sharpness examples use base-$g$ lengths and leading digits.

The extension of §8 to regular forward-invariant restrictions and hence [the additive rank obstruction](FiniteRanks.md) also works in these bases for $T$. We retain the ternary formulation for the leading-1 return, whose domain is defined in that base.
