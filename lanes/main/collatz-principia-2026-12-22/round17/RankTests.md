# Direct tests on the Round 17 return map

22 December 2026 · Lean and integer replay

## Map and target

Write $N(w)=3^{|w|}+[w]_3$ with the trits in $w$ written **most significant first**. The initial 1 is implicit. With entering carry $c$, scan a digit $d$ by emitting $\lfloor(3c+d)/2\rfloor$ and passing on $(3c+d)\bmod2$. Append a final 2 if the last carry is 1. With $E$ and $O$ meaning scans starting in 0 and 1, respectively, the [Round 17 return](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-17-output.md) is
$$
      R(0u)=O(u),\qquad R(1u)=E(E(u)),\qquad R(2u)=E(O(u)).
$$
Set $R(\varnothing)=\varnothing$. The required strict inequalities are exactly $f(Rw)<f(w)$ for all nonempty $w$.

[Arithmetic.lean](Arithmetic.lean) proves `TernaryReturn.collatz_iff`. Every positive integer reaches 1 under the ordinary map of [Challenge.lean](https://principia-math.com/api/collatz/file?path=Challenge.lean&raw=1) if and only if every word reaches the empty word under $R$. The arithmetic proof relates a scan to one shortcut step, checks when two steps can be grouped without missing 1, and shows that any leading-2 numeral enters the section in one shortcut step. The unshortened odd branch on the conjecture side is $3n+1$. This is an equivalence, with neither side assumed in the tests below.

## Eight actual steps with the carry visible at every trit

Here is a small direct instance of the more general [fixed-length balance](Carries.md). Write $x=N(w)$ with **ten** trits including the leading 1. At each position $i=0,\ldots,9$ from the units end read
$$
           z_i=\lfloor x/3^i\rfloor\bmod 6 .
$$
This one integer records both the trit and the incoming division carry from all higher trits. Allow a payment $A(z_i)+iB(z_i)$ and an arbitrary joint table on $(\lfloor x/3^8\rfloor,x\bmod18)$. Only the score at this length is constrained.

| Source $x$ | Next section point $N(Rw)$ | Weight |
| ---: | ---: | ---: |
| 20,407 | 30,611 | 1 |
| 21,055 | 31,583 | 18 |
| 21,775 | 32,663 | 2 |
| 21,847 | 32,771 | 5 |
| 28,649 | 21,487 | 4 |
| 29,153 | 21,865 | 2 |
| 32,033 | 24,025 | 4 |
| 32,537 | 24,403 | 16 |

The first four take an odd shortcut. The last four take an odd and then an even shortcut. Weight 26 goes each way between $(3,13)$ and $(4,11)$. In bin order $0,\ldots,5$, both endpoint sets have weighted counts $(0,128,56,114,76,146)$ and position sums $(0,698,332,528,362,420)$. Thus no choice of these real tables can strictly decrease on all eight steps. The proportion of odd departures, weighted per shortcut, is $52/78=2/3$.

[Compact.lean](Compact.lean) checks this example and a second one with 50 single returns at full length 24. The latter reads $\lfloor x/3^i\rfloor\bmod36$ for $0\le i\le22$, representing two trits and two carry bits, and a joint table on the leading two trits and $x\bmod36$. Both lists were obtained by solving for positive weights on actual equal-length steps with fixed end transitions, then recovering integer coefficients on the selected support. The Lean proofs `Carry.one_no_rank` and `Carry.two_no_rank` and the [whole-integer check](verify_compact.py) require no optimization software.

## Changing only the first free trit

Two short paths, with the initial 1 suppressed, force opposite comparisons.
~~~
0111 → 202 → 0222 → 2222 → 1111
1001 → 0001
~~~
On suffix 111 the leading 0 must outrank 1. On suffix 001 it must be the other way around. Thus no rank of the form $F_u(v_d)$ on the four-trit inputs can descend if the $v_d$ are totally ordered independently of $u$ and each $F_u$ is monotone. In particular an ordinary ordinal sum $L(u)+v_d+U(u)$ fails, even though the two context terms may inspect the whole suffix and ordinal addition is noncommutative.

[Balance.lean](Balance.lean) proves `opposite` and `no_mono_head`. [Reversals.lean](Reversals.lean) repeats a 16-trit block through the scans to force opposite comparisons at **every** free length $20+16j$, $j\ge0$. The order chosen for the head can vary between lengths. The theorem `no_head_above` permits omitting the strict inequalities below any fixed free length.

## A hidden interval at every long suffix

A small example in ordinary numbers is $139\to209\to314\to157$ under the shortcut map. The full ternary endpoints are $12011$ and $12211$. They have the same length, first two trits and last two trits, and the same parity at each prefix from the end of the changed trit onwards.

[Visibility.lean](Visibility.lean) proves the following more general statement, `Visibility.invisible_block`. For every $h,c\ge0$ there is **one** positive gap size
$$
               g\le(c+1)6\cdot3^h+c+2
$$
that works for every leading prefix $p\in[3^h,2\cdot3^h)$ and every suffix length $b\ge0$. There are two different words joined by a nonempty $R$ path, each of length $h+g+b$ after suppressing the leading 1, with

* identical prefix $p$ and identical low $b$ trits,
* identical registers $\lfloor N/3^i\rfloor\bmod 2^c$ for every $0\le i\le b$,
* every departure on the return path at least $2\cdot3^b$ in value.

Thus any genuinely decreasing rank must distinguish some such pair even if only required above a fixed floor. This applies to an arbitrary function into a preorder. It permits all the suffix registers together and arbitrarily long suffixes. It does not assume that the function is additive. The important quantifier is **some pair** for every given prefix and suffix length. The suffix content is chosen by the construction.

The proof first chooses $c<r\le(c+1)6\cdot3^h$ and $t\ge r$ with $3^r/2^t$ close to 1 using [a finite pigeonhole argument](Scale.lean). Then [congruences](Congruences.lean) enforce $r$ odd departures followed by $t-r$ even ones. The endpoint $y$ satisfies $2^t y+2^r=3^r(n+1)$. The Chinese remainder theorem gives $y\equiv n\bmod 3^b$ and $y\equiv n\equiv -1\bmod2^c$. The [interval calculation](Interval.lean) places both numbers inside the desired leading block with $g=r+c+2$. Finally the proof groups the arithmetic steps into returns and cancels equal low trits to get all the prefix congruences.

## Position-specific lookup tables

The following tests even allow different arbitrary lookup tables at different selected positions, including widely separated positions. Each row is an actual positive-length path. If the scores were strictly decreasing, every source would outrank its destination. The positive integer weights make the two weighted totals equal, by exact joint histograms of the permitted observations.

| File and theorem | Permitted summands on the endpoint set | Paths | Return steps | Shortcut steps |
| --- | --- | ---: | ---: | ---: |
| [Combined.no_rank](Combined.lean) | For 8 free trits, any triple of trits and any pair among those 8 trits and the 8 prefix residues modulo 4 | 757 | 1,652 | 2,648 |
| [Mixed.no_rank](Mixed.lean) | For 9 free trits and $2^{14}\le N<2^{15}$, any pair among the 9 trits and the 14 nonleading binary digits of $N$ | 411 | 997 | 1,586 |

The two rows concern different classes. Within a row, arbitrary finite sums of **all** the permitted tables are allowed, with arbitrary values at inputs outside that endpoint set. The pair counts are $\binom{16}2=120$ and $\binom{23}2=253$. In the first case there are also $\binom83=56$ triple tables. Prefix registers start with 1 before the first free trit. The Lean results work in any linearly ordered cancellative additive commutative monoid with compatible order, including real values. The separate [finite-state argument](FiniteRanks.md) covers different models of ordinal computation.

[verify.py](verify.py) checks all paths using both digit scans and integer shortcuts and also checks that they are first returns to the specified free length. The least shortcut departures in the two lists are 667 and 959. The Lean obstruction only needs a nonempty path, so the first-return and minimum statistics are additional Python checks.
