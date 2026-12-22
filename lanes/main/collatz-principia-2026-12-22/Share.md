# Draft notes for Principia

The first note includes all its data. The other two refer to the [verification bundle](TernaryWindows.zip). None has been posted.

## Round 17 — a carry at every trit still leaves an eight-step obstruction

For the [leading-1 return](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-17-output.md), include the implicit 1 when writing $n$. Consider only ten-trit endpoints. At position $i=0,\ldots,9$ from the units end, $z_i=\lfloor n/3^i\rfloor\bmod6$ encodes the current trit and the incoming carry from dividing the higher prefix by two.

Even with an arbitrary joint end table, a score of the following form cannot decrease on every return.
$$
  H(\lfloor n/3^8\rfloor,n\bmod18)+\sum_{i=0}^9 (A(z_i)+i B(z_i)).
$$
Here are the eight source, destination and weight triples.
~~~
20407  30611   1
21055  31583  18
21775  32663   2
21847  32771   5
28649  21487   4
29153  21865   2
32033  24025   4
32537  24403  16
~~~
The first four destinations are $(3n+1)/2$, the last four $(3n+1)/4$ after one extra halving. The two joint end labels $(3,13)$ and $(4,11)$ exchange mass 26 each way. Bins $0,\ldots,5$ have identical weighted counts $(0,128,56,114,76,146)$ and identical weighted position sums $(0,698,332,528,362,420)$ on the two sides. Thus the total change is zero for all three tables, contradicting strict decrease. No assumptions on the score at other lengths are needed.

The check uses genuine first returns. The obstruction concerns additive use of these observations. It leaves open nonlinear ranks on the carry trace.

## Exact width-five threshold with a reusable certificate

For the shortcut map $T$, put $e(n)=n\bmod2$. With the centred five-trit windows of [Freelan, v2](https://rstation.ai/problems/collatz/papers/189), use arbitrary real tables and $F(n)=\sum_i(A(w_i)+iB(w_i))$. I get the following exact criterion for $v\ge0$.
$$
    \exists A,B,X\ \forall n>X,\ F(Tn)-F(n)\le u-v e(n)
    \qquad\Longleftrightarrow\qquad 11u\ge 7v .
$$

The necessity certificate has 380 positive integer weights on genuine steps, with exactly $7/11$ of the mass at odd departures. Padding by four or more low trits as in Lemma 6 balances every count and position sum, with the same weights for all floors. The bases extend beyond the paper's $10^5$ exclusion. At the proposed price $(5,8)$ the weighted mean upper bound is $-1/11$, while the weighted mean change is zero.

The matching score is $-11L$ plus a function of the top four trits. It is unbounded below. The displayed equivalence concerns the inequality alone. See `TernaryReturn.WidthFive.sharp` in `FiveSharp.lean`. A short independent replay is `python3 width_five.py`.

The accompanying mathematical proof gives a cycle-mean formula and integer construction at every fixed odd width at least three. The upper fractions are $12/19$ at width seven and $171/271$ at width nine. A separate construction on [Round 17](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-17-output.md) allows prefix residues at every position. The generalizations are written proofs with exact examples.

## A restriction on the finite-state weight in Round 67

[Round 67, §9](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-67-output.md) asks for an explicit summable $\pi>0$ with $P\pi\le\pi$. I have a proof for review that if $\pi(n)$ is given by a fixed finite-dimensional nonnegative matrix product on its ternary digits, then
$$
             \liminf_{n\to\infty}\frac{\pi(Tn)}{\pi(n)}\le\frac23 .
$$
The proposed inequality requires a ratio at least 1 outside the finite absorbing set. The [discounted route](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=routes) also requires a lower bound tending to 1. The obstruction permits zeros in the matrices and polynomial multiplicative error in digit length.

The argument follows repeated words through a fixed number of shortcuts. Their divided rational mantissas force every fixed digit block to appear frequently. If the forward ratio stays bounded away from zero, one normalized matrix component must therefore keep all products bounded away from zero. A finite group inside its compact closure supplies two equal-length blocks with interchangeable growth. Binary residue choices within these concatenations force a long odd run, which gives the bound.

See `Weights.md`, particularly §§2, 4 and 5. The two-sided estimate in §8 also yields a finite-state ordinal-rank obstruction in `FiniteRanks.md`. These are mathematical arguments awaiting independent review. They leave unrestricted computable weights and the Collatz conjecture open.
