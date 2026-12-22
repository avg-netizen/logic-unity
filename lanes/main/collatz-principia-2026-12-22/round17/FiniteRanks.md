# Which finite-state ordinal ranks fail on the ternary return?

22 December 2026 · A corollary of [Weights, §8](Weights.md#8-a-second-direction-and-strict-ranks)

A rank is required to decrease on the three cases of [Round 17](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-17-output.md). Here is a restriction on a natural class of machines for generating it. The result concerns actual return steps. It allows an arbitrary fixed starting floor.

## 1. Additive outputs

Consider a finite automaton on ternary numerals, with an additive vector on every transition, and possibly initial and final payments. The vector has a fixed finite number of real coordinates, compared lexicographically. There must be an accepting run for every sufficiently large input in the domain. We allow multiple runs if they give the same vector on the same word. Reading from the other end is allowed, since we can reverse the graph, interchange initial and final data, and add the same labels in reverse order.

**Theorem.** No such vector strictly decreases on every sufficiently large step of $T$ or the leading-1 return $R$. The assertion also holds on integers prime to 3. The coordinates need no sign or lower-bound hypotheses.

**Proof.** We can use an unambiguous automaton. In the run alphabet, the accepting runs form a regular language. Runs for which a lexicographically earlier accepting run reads the same input are also regular, by guessing the competing run in parallel. Remove them. This retains precisely one run per accepted word. If there are silent moves, first remove silent loops from paths and group the finitely many simple silent stretches with the next letter or the terminal payment. This preserves at least one accepting run and its value under the uniqueness hypothesis.

We will restrict the domain further during the proof. Write $S$ for the chosen map. Allow **any infinite regular set of numerals** $\mathcal A$ preserved by $S$ on sufficiently large inputs. The initial domains named above have this property. The two-sided ratio bound [Weights (6)](Weights.md#8-a-second-direction-and-strict-ranks) still holds on $\mathcal A$, with the liminf taken along it. To see this, intersect the matrix reader with a deterministic automaton for $\mathcal A$ by attaching its state to the matrix index, assigning zero terminal weight off the set. Trim this product reader. The loop words in §2 and the block words in §4 there have positive reader value, so are in $\mathcal A$. Their tested iterates stay in $\mathcal A$ because all intermediate departures are large. The argument uses fixed times at first, then times of order $L/\log L$ on inputs of length $L$, with each shortcut decreasing the integer by at most a factor of two. Summability and the counting argument of §3 there are unnecessary.

Suppose the lexicographic score decreases. Its first coordinate $f_1$ is weakly decreasing. Give the unambiguous reader the multiplicative weights $\exp(-c)$ on each payment $c$ of this coordinate. The resulting nonnegative sum-product reader equals $w(n)=\exp(-f_1(n))$ on the domain, since there is just one accepting run. Initial or final multiplicative factors are allowed. The liminf of the forward ratio, measured per shortcut, is at least 1. The bound
$$
     1\le\min\{r^{1-\log_3 2},r^{-\log_3 2}\}
$$
forces the maximal growth rate $r$ of the trimmed reader to equal 1.

In particular every cycle in this reader has nonnegative **additive** cost in the first coordinate. Otherwise its multiplicative weight would exceed 1, contradicting the defining diagonal bound for $r$. We can thus reweight edges to have nonnegative costs, by adding the shortest distance from an initial vertex to the tail and subtracting the distance to the head. Adjust the finitely many final payments to preserve total costs. Shortest distances exist by cycle deletion. Equivalently, decompose paths into simple paths and cycles.

Consequently only finitely many distinct scores of this coordinate occur below any fixed bound, and each such level is a regular language. Indeed there are finitely many positive edge costs, so at bounded cost only boundedly many positive edges can occur. A finite-state test remembers their counts up to that bound, with the final payment handled at acceptance.

There is an infinite set of inputs with bounded first coordinate. For example the two-block construction in [Weights (5)](Weights.md#4-two-interchangeable-blocks) gives arbitrarily long words with $w(n)\ge c>0$ since $r=1$. Choose the least first-coordinate value occurring infinitely often. Its level set is an infinite regular language $\mathcal A'$ preserved by $S$ on the tail. Indeed the smaller values occur at only finitely many inputs in total, and $Sn\ge n/4$ excludes them for sufficiently large $n$.

Restrict to $\mathcal A'$ and drop the first coordinate. The same argument applies to the shorter tuple. After finitely many restrictions the empty tuple would strictly decrease on an infinite set, a contradiction. This reasoning allows a drop in an earlier coordinate to mask an arbitrarily large increase in a later one. Replacing lexicographic weights by a fixed small real perturbation would require extra justification.

## 2. Ordinary ordinal addition is included

Suppose a finite-state transducer emits a word of labels from a fixed finite list of arbitrary ordinals, and the output value is their **ordinary ordinal sum in emitted order**. Allow a finite lexicographic tuple of such values, with agreement of values across accepting runs. No such rank works.

In Cantor normal form the labels use finitely many distinct exponents. Read the emitted list from the right, remembering the largest exponent seen so far, with an additional state for the empty or zero suffix. When adding the next label on the left, discard its terms with exponent strictly below that remembered exponent. Keep its coefficient at equality and all coefficients above. Update the maximum. This is the ordinal addition rule, including absorption of the discarded terms. The surviving finite coefficients add coordinatewise. A finite-state annotation can be read backwards or guessed and checked from the right boundary. The result is an additive tuple ordered by decreasing exponent, so §1 applies. The same argument with no deletions covers the commutative natural sum.

## 3. Explicit nested ordinal notation

There is also a consequence for a machine emitting a **fully parenthesized** notation with unary coefficients. Consider the following grammar, with all parentheses and separators written in the output.
~~~
Z                         zero
E(i)                      epsilon number with index i
N(e,111...1,s)            omega to the power e times the unary coefficient, plus s
~~~
Require the ordinary normalized forms. Each coefficient is positive, the remainder is strictly below $\omega^e$, and the duplicate $N(E(i),1,Z)$ is excluded. Require every accepting output to be valid, with one value per input. No such transducer gives a descending rank.

**Bounded shapes.** The full output language of a finite transducer on a regular input domain is regular. Forget the inputs on its edges, expanding finite output strings to paths. A regular language consisting only of balanced strings of parentheses has bounded nesting depth. Otherwise a path to maximum depth passes through the same automaton state at two different depths, and repeating that segment produces an accepted string with nonzero net parenthesis count. Here every constructor except $Z$ has its own parentheses, so the depth bound gives only finitely many possible trees after suppressing coefficient lengths.

**Comparison by a fixed tuple.** At any fixed depth there is a finite lexicographic tuple representing the order, with entries given by constants depending on the tree shape and individual unary coefficients. To check this, follow the first child of $N$ until reaching a base $Z$ or $E(i)$. Record, in order,

1. base type, with $Z$ first, then the recursively encoded index for an epsilon base,
2. the number of $N$ nodes traversed,
3. from the innermost such node to the outermost, its coefficient and the recursively encoded remainder.

Use fixed slots for the depth bound, padding unused positions by zeros. In the first slot the epsilon index recursion has strictly smaller depth, and the same holds for each remainder. For justification, a node is above its own base, including when the base is an epsilon number, because the duplicate single copy is disallowed. A chain on a smaller base stays strictly below a larger epsilon base, by closure below that epsilon number and the bound on the remainders. At a common base, comparing nodes first compares their exponents, so a longer chain wins. For equal lengths, after the first exponent tie compare coefficients and remainders and work outwards. This proves the comparison rule by induction. It does not require expanding epsilon numbers.

A finite-state machine can guess the shape from the finite list, verify it while scanning, count each coefficient in the designated slot, and pay the shape constants once. Composing with the proposed generator would give a tuple as in §1.

The hypotheses on the syntax matter. This does not cover a program with unbounded memory, a recursive normalizer validating outputs after generation, or arbitrary positional representations of coefficients. The conclusion places a restriction on generating the rank. A larger available ordinal by itself does not evade it.
