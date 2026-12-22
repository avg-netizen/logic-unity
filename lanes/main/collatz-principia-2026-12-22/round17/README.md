# Ternary Collatz certificates for Rounds 17 and 67

22 December 2026 · Independent research notes and checks

For a short example that can be checked by hand, see [eight returns with visible carries](RankTests.md#eight-actual-steps-with-the-carry-visible-at-every-trit). The main Lean result is the **exact width-five threshold**. The broader results address the carry-sensitive rank in [Round 17](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-17-output.md) and the summable weight in [Round 67, §9](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-67-output.md). These are obstructions to particular proof strategies. Neither convergence nor a counterexample follows.

## A 380-row certificate with a matching score

Use the shortcut $T(n)=n/2$ if $n$ is even and $(3n+1)/2$ otherwise. Let $e(n)=n\bmod 2$. Write $w_i$ for the five ternary digits centred at genuine position $i$, numbered from the units end starting at zero and using distinct low and high sentinels. Let
$$
                   F(n)=\sum_i\big(A(w_i)+i B(w_i)\big)
$$
with arbitrary real tables. For $v\ge0$, the exact feasibility test is
$$
       \bigl(\exists A,B,X\ \ \forall n>X,\quad F(Tn)-F(n)\le u-v e(n)\bigr)
                  \quad\Longleftrightarrow\quad 11u\ge7v .
$$

No lower bound on $F$ is imposed here. The proposed price $(5,8)$ fails above **every** floor, since $55<56$.

[Freelan's v2 paper](https://rstation.ai/problems/collatz/papers/189) gives 464 width-five rows at floor 64 and identifies larger floors and widths from seven as open questions about exact witnesses. It also excludes padded witnesses built solely from bases up to $10^5$. The 380 bases in [FiveData.lean](FiveData.lean) range from 20,659 through 746,143,163. They were found by a finite flow search on doubling paths, extracting the support and recovering integer weights from an exact nullspace. All evidence used in the proof is in the file. No search or rounding assumption is needed for replay.

For each row with base $n$ use $x=3^h(n+e(n))-e(n)$, the padding of Freelan's Lemma 6. These are genuine shortcut steps $x\to Tx$. At $h=4$ the least input is 1,673,459 and all counts and position sums across the 294 observed windows agree between sources and targets. The same multiplicities work at every $h\ge4$. Adding padding just translates the noncancelling positions. The weighted odd fraction is $7/11$. Hence summing the proposed price requires $0\le u-7v/11$.

Conversely for $n\ge81$ take $F(n)=-11L(n)+V(p)$ with $p$ the leading four trits as an integer. [FiveCap.lean](FiveCap.lean) gives the eleven values of $V$ and realizes them using the single window with one high sentinel. [FiveSharp.lean](FiveSharp.lean) proves the price $(7,11)$ and scales by $v/11$. This matching score is unbounded below. For the **lower-bounded** question, the mathematical argument in [Carries §8](Carries.md#8-the-effect-of-a-bounded-correction-or-a-lower-bound) gives the stronger exact condition $u\ge v$.

## Where to look

| Question | Result | Evidence |
| --- | --- | --- |
| Is this the proposed return problem? | Ordinary positive-start Collatz iff every free word reaches the empty word | [Arithmetic.lean](Arithmetic.lean), Lean |
| Can a fixed view of the trits and carries suffice? | Hidden-block paths above every floor, opposite comparisons, and exact balances for position-specific and mixed-base tables | [Rank tests](RankTests.md), Lean and Python |
| What is the sharp width-five price? | $7/11$ for the inequality alone | [FiveSharp.lean](FiveSharp.lean), Lean and Python |
| Does adding finite carry registers at every position help? | Same-length balances for any fixed modulus, width and position degree, even with length-specific coefficients | [Carries](Carries.md), mathematical proof and generator |
| Can one list be reused at arbitrarily large floors? | Yes for each fixed centred width and position degree on $T$ | [Construction](Construction.md), mathematical proof and generator |
| Can a balance include steps chosen in advance? | Yes on ternary units for a polynomial model, including joint end terms | [Windows](Windows.md), mathematical proof |
| Can a summable weight be a nonnegative matrix product? | Its worst asymptotic forward ratio is at most $2/3$ in every odd base for $T$ | [Weights](Weights.md), mathematical proof |
| What about a general finite-state additive or ordinal rank? | No strict lexicographic additive rank, including ordinary sums of finitely many fixed ordinal labels and specified nested output syntax | [Finite ranks](FiniteRanks.md), mathematical proof |

[Principia's routes](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=routes) already give an obstruction to uniform drift for affine window scores with a bounded correction. The exact balances, matching thresholds and finite-state arguments here address more specific certificate and representation questions.

## Reproduce the results

Use Python 3.10 or newer with only the standard library. Run inside this directory.

~~~sh
python3 width_five.py
python3 verify.py
python3 verify_compact.py
python3 regression.py
python3 verify_constructed.py 7
python3 verify_constructed.py 7 --lower --extra 103
python3 verify_constructed.py 7 --degree 2
python3 verify_fixed.py
~~~

The first command reads the Lean data directly. Add `--rows` to print the integer bases and weights. The regression suite expands small compressed examples, compares actual shortcut steps to scans and rejects altered certificates. For independent generation and verification use the file modes below.

~~~sh
python3 construct.py 7 --emit /tmp/seven.jsonl
python3 verify_constructed.py 7 --file /tmp/seven.jsonl
python3 fixed.py --modulus 5 --ends 3 --degree 2 --lower --shortcut --emit /tmp/fixed.json
python3 verify_fixed.py /tmp/fixed.json
~~~

Observed affine centred balances, including optional runs of `python3 verify_constructed.py 9` with and without `--lower`, are below. The row counts refer to the general construction. The separate width-five Lean certificate is smaller.

| Width | Minimum odd fraction | Maximum odd fraction | Rows at the maximum |
| ---: | ---: | ---: | ---: |
| 3 | 3/5 | 2/3 | 174 |
| 5 | 5/8 | 7/11 | 1,546 |
| 7 | 29/46 | 12/19 | 13,894 |
| 9 | 94/149 | 171/271 | 125,022 |

The larger examples describe extremely long numerals via repeated trit blocks. The checker verifies the repeated histories. Width nine used about 0.65 GB of memory here. The number of graph states grows exponentially with the width.

### Lean

Use a built Mathlib environment. Tested with Lean 4.32.0-rc1, commit `b4812ae53eea93439ad5dce5a5c26591c31cb697`, and [Mathlib at `360da6f`](https://github.com/leanprover-community/mathlib4/tree/360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56). For example set `HERE` to the absolute path of this directory and run the following from the Mathlib project or a project depending on it.

~~~sh
lake env python3 "$HERE/check_lean.py" five
lake env python3 "$HERE/check_lean.py" compact
lake env python3 "$HERE/check_lean.py" visibility
lake env python3 "$HERE/check_lean.py" tables
lake env python3 "$HERE/check_lean.py" all
~~~

The last command includes all the others. It builds the 17 files in dependency order into a fresh temporary directory. The two large lookup-table checks dominate the runtime. The named results reported only subsets of `propext`, `Classical.choice` and `Quot.sound` in the local replay. Concrete computations use kernel reduction. This package has not been certified by Principia's comparator or entered in its ledger. The mathematical proofs outside the specified Lean files have not been formalized.
