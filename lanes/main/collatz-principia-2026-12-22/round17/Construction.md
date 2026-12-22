# Constructing a single list that works above every floor

22 December 2026 · Integer algorithm for the centred ternary windows

For the original odd-width windows on shortcut Collatz, this gives an explicit alternative to the separation proof in [Windows §8](Windows.md#8-exact-parity-price-cutoffs-and-one-witness-for-every-floor). It realizes any simple leading cycle, for every fixed polynomial degree in position. It uses the padding observation of [Freelan, Lemma 6](https://rstation.ai/problems/collatz/papers/189/v1). The implementation generates either extreme cycle. The [fixed-length algorithm](Carries.md) is a separate construction that also allows carry registers.

Let $k=2r+1\ge3$, $m=2r$, $K=3^m$, $N=3K$ and $V=2K$. Number centres from the units digit, with separate low and high sentinels. For each centred window record the sums of $i^d$ at its occurrences, for $0\le d\le D$. We subtract **target from source**. Equality of these moments balances all real polynomial payments in the position alone.

## The integer lift

Ordinary windows have edges $i\in[0,N)$ from $i\bmod K$ to $\lfloor i/3\rfloor$. For doubling, edges $z\in[0,2N)$ go from $z\bmod V$ to $\lfloor z/3\rfloor$. They contribute
$$
                   f_z=\mathbf e_{z\bmod N}-\mathbf e_{\lfloor z/2\rfloor}
$$
to the difference between the doubled and original words. Let $a$ be an integer vector of total zero and zero outgoing-minus-incoming mass on the ordinary graph. We want integers $g_z$ of zero imbalance on the doubling graph with $\sum_z g_z f_z=E a$.

Put $S_i=\sum_{j<i}a_j$. Choose $E=2^{2K}-1$. Solve the cyclic equations
$$
                   2U_i-U_{2i\bmod N}=E S_i .
$$
Multiplication by 2 permutes the residues. For an orbit of length $p$, use
$$
 U_i=\frac{E}{2^p-1}\sum_{j=0}^{p-1}2^{p-1-j}S_{2^j i\bmod N}.
$$
This is integral since $p$ divides the order of 2 modulo $N$, which divides $2K$. Use $U_N=U_0=0$. Put $u_i=U_{i+1}-U_i$, $g_z=u_{z\bmod N}$. Differencing the equations gives
$$
          2u_i-u_{2i\bmod N}-u_{(2i+1)\bmod N}=E a_i .
$$
This is the required projection, and $g$ is a circulation by the boundary calculation in [Windows §3](Windows.md#3-a-finite-lift-of-every-zero-total-circulation). Optionally subtract $\min u$ from every $u_i$ to make the circulation nonnegative.

The shared routine `lift` also handles $K=Q3^{k-1}$ in [Carries](Carries.md). Write $N=2^b n$ with $n$ odd, $3\mid n$. Take $E=2^b(2^{\mathrm{ord}_n(2)}-1)$. First solve the cycles on multiples of $2^b$. All these $U_i$ are multiples of $2^b$. For the remaining indices work backwards along $i\mapsto2i\bmod N$, dividing by 2 at most $b$ times. Each division is exact.

## From a path to a genuine step

Set $H=K/3$. The leading graph on $H\le p<3H$ has successors $\lfloor3p/2\rfloor,\lfloor3p/2\rfloor+1$ for $p<2H$, and just $\lfloor p/2\rfloor$ otherwise. Take a simple cycle. For an arc $p\to q$ set
$$
        e=\mathbf1_{p<2H},\qquad
        j=\begin{cases}p&e=0,\\\max(3p,2q)&e=1.\end{cases}
$$
Then $\lfloor j/2\rfloor=q$, $\lfloor j/K\rfloor=e$ and $\lfloor j/3^e\rfloor=p$.

Choose a doubling path of length $l\ge k$ from $s=e(V-1)$ to $j$. Its trits, read from the units end, are $\lfloor z/V\rfloor$ on successive edges. Let their value be $X$. The final vertex is $\lfloor(s+VX)/3^l\rfloor$. A connector of length $k$ between any two vertices $s,j$ is obtained with $X=\lceil(j3^k-s)/V\rceil$. Indeed the rounding error is less than $V<3^k$, and $0\le X<3^k$.

The base shortcut step and the padding operation are
$$
       2X+e\longrightarrow 3^e X+2e,\qquad
       E_{e,h}(x)=3^h(x+e)-e .
$$
Pad **both** ends using the departure parity $e$. The operation appends $h$ zeros or twos and commutes with this step. Start with $h=m$. The terminal vertex says that the top $m$ trits of $X$ encode $q$, and that the top of $2X+e$ encodes $p$, with one extra trit on the latter precisely when $e=1$. For example, the terminal formula is
$$
 j=2\left\lfloor X/3^{l-m}\right\rfloor+
       \left\lfloor(2(X\bmod3^{l-m})+e)/3^{l-m}\right\rfloor ,
$$
since $e(V-1)$ accounts for the low history of zeros or twos and its entering carry. The padded lengths on both sides are $L=m+l+e$.

For an ordinary window write $C$ for its signed count and $M_d$ for its signed moment, using vectors over the windows. Reading the path produces the ordinary count vector
$$
                 C=\sum_{z\text{ on path}} f_z
                         + e(\mathbf e_j-\mathbf e_{N-1}).
$$
Indeed on path edge number $a=0,\ldots,l-1$ the doubled window is centred at $a+r$, the original at $a+r+e$. For $e=1$ the doubled word has a final high window $j$ at $l+r$ and the target an extra all-twos window at $r$. This is also a formula for all the moments. Low sentinel windows are identical. Every high sentinel window depends on the top $m$ trits and its fixed distance from the top. Increasing the common padding of this row by $h'$ leaves count differences unchanged and translates the noncancelling centres by $h'$.

## Positive count balance

There is an even arc because the vertices strictly increase below $2H$. Use it as root, with base path $B$ from 0. Choose connectors $P_v:0\to v$ and $R_v:v\to0$ for every doubling vertex $v$. Reserve at the root
* one unit row $P_vR_vB$ for each vertex,
* one unit row $P_{s(z)}zR_{t(z)}B$ for each edge $z$, using its source and target.

This gives $4V$ unit rows. Give every other arc its base path with mass $4V$. Sentinel counts balance around the cycle. The aggregate ordinary count difference $A$ has total zero since the two lengths of each row agree. It has zero boundary since low vertices agree within rows and top vertices match around the cycle.

Lift $-A$ to a nonnegative integer circulation with projection $-E A$. Split it into cycles of weights $\omega$ by repeatedly removing the minimum weight on a positive cycle. Assign each cycle to a vertex $v$ on it. Choose an integer $J$ with $EJ$ greater than the total weight assigned to any individual vertex. Multiply all existing masses by $EJ$. For each cycle of weight $\omega$ at $v$, replace $\omega$ units of the corresponding vertex row by
$$
                      P_v\,(\text{cycle})^J R_v B.
$$
The count change is $-EJ A$ in aggregate. All reserved rows retain positive weights, the mass of every arc is unchanged by the replacements and all counts now balance.

**Signed corrections for later use.** Any zero-total ordinary circulation $a$ has, up to the factor $E$, a signed representation by count vectors of the reserved rows. Lift $a$ to $g$, keeping signs. Put coefficient $g_z$ on the edge row for $z$ and minus the total outgoing mass at $v$ on its vertex row. The sums of coefficients vanish, both connector families cancel by conservation, and the common path $B$ cancels. Thus $\sum_i a_i C_i=E a$ with $\sum_i a_i=0$. Any padded copy of a reserved row still has its original count vector.

## Correcting position moments

Suppose positive weights $w_i$ already balance orders below $d$, with $d\ge1$. Use row lengths $L_i$, ordinary counts $C_i$ and moments $M_{d,i}$. The residual
$$
                    A_d=\sum_i w_i(M_{d,i}-L_i^d C_i)        \tag{1}
$$
is a zero-total ordinary circulation. For this assertion, first include the sentinel windows. The low ones cancel within rows. Each high sentinel pattern occurs at a fixed distance $a$ from the top if present. The factor $(L_i-a)^d-L_i^d$ has degree below $d$ in $L_i-a$, so all such coordinates vanish. The ordinary total is zero within rows by equal lengths.

To check the ordinary boundary, the ordinary centres run from $r$ to $L_i-1-r$ and describe successive edges. Apply outgoing minus incoming to their weights $g(x)=x^d-L_i^d$. The initial vertex is identical at both ends of the step. The interior vertices have coefficients $g(x)-g(x-1)=x^d-(x-1)^d$, so they cancel in aggregate by lower ordinary moments, including the equal initial vertices if needed. The terminal coefficient $-g(L_i-1-r)$ has degree at most $d-1$ in $L_i$. The terminal vertex is exactly the top block identified by the window with one high sentinel, at centre $L_i-r$. Lower moments of that window cancel the terminal term. This proves the assertion.

Take the signed correction $\sum_i a_i C_i=-E A_d$ from the reserved rows. Use zero coefficients on all other rows. This equation also holds on sentinel counts, since the coefficients sum to zero at the root.

**First moments.** Multiply weights by $E$. Choose a large integer $B'$ and give each row mean final length $B'+a_i/(E w_i)$ by splitting its new integer weight between the two adjacent integer lengths. Take $B'$ so neither length is below $L_i$. All shifts are extra low padding. The order-one aggregate becomes
$$
           E A_1+ E B'\sum_i w_i C_i+\sum_i a_i C_i=0 .
$$
This is the optimized method used even if only counts were requested.

**Higher orders.** For $d\ge2$ set $v_i=a_i-Ew_i L_i^d$. Thus $\sum_i v_i C_i=-E\sum_i w_i M_{d,i}$. Make $d+1$ copies with additional padding $jS$, $0\le j\le d$, of respective weights
$$
              E w_i d! S^d+(d+1)v_i(-1)^{d-j}\binom d j .
$$
Choose a common positive integer $S$ large enough for strict positivity. The alternating sum annihilates lower powers of $j$ and pays $d!$ on $j^d$. The equal part of the weights contributes $(d+1)E d! S^d\sum_i w_i M_{d,i}$ in order $d$ because all lower orders already balance. The other part cancels it. Lower orders stay balanced. The mass of every original row has changed by the same factor after summing its copies. At least one copy of every reserved row is still available, so induction applies.

All weights are now positive integers and the odd proportion is the cycle mean. Remove exactly $m$ trits of padding from each row to specify its new base. Every common padding of at least $m$ then gives the same balance by the binomial theorem. Increasing it sends every source above any prescribed floor.

## Replaying compressed integers

`construct.py` records a row as a hexadecimal weight, parity, padding, and a list of pairs consisting of a trit string and a repetition count. The strings specify $X$, least significant trit first. The stored padding already includes $m$. A repetition of a directed cycle can specify an extremely long integer.

`verify_constructed.py` reads these strings as digits. It performs the doubling with carry, checks that every repeated block closes its carry and window history, uses both sentinels, and sums powers of positions on the resulting arithmetic progressions. It does not use the lift or flow data when reading a file.

~~~sh
python3 construct.py 7 --emit /tmp/seven.jsonl
python3 verify_constructed.py 7 --file /tmp/seven.jsonl
python3 verify_constructed.py 7 --file /tmp/seven.jsonl --extra 103
python3 verify_constructed.py 7 --lower --degree 2
~~~

The first list generated at width seven has 13,894 weighted rows with fraction $12/19$. The smallest and largest lengths are 27 and 2,112,191,760,908,762. These sizes make direct expansion unsuitable. For width five, the separate compact 380-row Lean certificate can be checked by ordinary digit expansion.
