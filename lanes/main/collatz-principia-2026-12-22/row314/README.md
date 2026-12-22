# Row 314 · What remains after a signed reduction

22 December 2026 · Local research and verification

**The most useful result for the current comparison is a rank change with a controlled cost.** It removes the whole class $2^{68}\mid x+1$ from the possible active addresses. Any newly active comparison has to be one of three explicitly given comparisons on the same line, with a unique old active source in that class. There is a separate result for the earlier centre $-142/17$ that the [22 December discussion](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-053ba444d0) left open. In the strict size model one helper cannot cover it, while two work together.

Both results concern **methods for proving comparisons**. Row 314 and the Collatz conjecture remain open. The new rank can move an obligation to a larger physical address. The number of surviving active comparisons need not decrease. [Short note for discussion](Share.md) · [Local verification log](Verification.txt).

## Which problem this addresses

For the shortcut map $T$ taking an even $z$ to $z/2$ and an odd $z$ to $(3z+1)/2$, let $P$ satisfy $P(z)\leftrightarrow P(Tz)$. A physical comparison at $b>0,\ b\equiv1\bmod9$ is $Q_P(b)=[P(b)\leftrightarrow P(9b-1)]$. Put
$$
B(n)=7570+294912n,\qquad X(n)=506+19683n,\qquad Y(n)=3X(n)-2.
$$
At physical address $B(n)$ the two arms after 15 steps are exactly $X(n),Y(n)$. Write $F_P(n)$ for the statement $P(X(n))\leftrightarrow P(Y(n))$.

Principia's [PowerFiveHundredTwelfthRank.normalized_iff](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerFiveHundredTwelfthRank.lean&raw=1) makes the open steps equivalent to $\forall n,\ F_{\rm ReachesOne}(n)$. The later [PowerOrbitTail](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerOrbitTail.lean&raw=1) imposes further conditions on where induction can first fail. The universal comparison and the guarded induction are distinct questions. The proofs here address each separately.

This is a standalone Mathlib development. It verifies the 15-step normalization and all the local identities. It states the external reduction and the properties needed from the old rank as explicit hypotheses. No copy of the Principia checkout, server-side build or comparator validation is implied. The internal definitions can be compared with [Active](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FRow314CriticalTransfer.lean&raw=1), [Match](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerOrbitRank.lean&raw=1) and [Outside](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerDirectForest.lean&raw=1).

## The reduction

A signed comparison records whether two labels disagree. Along a path, intermediate labels occur twice and cancel. This use of failure parity lets successive comparisons be traversed in either direction, including a reversed middle comparison. It also keeps the hypothesis on $P$ identical throughout the argument.

Define `Required n` by **all three** conditions below.

* The two arms still differ as integers after 24 simultaneous steps.
* The index is outside the 352 disjoint progressions in [links.tsv](links.tsv). On each of those progressions the comparison equals one at a strictly smaller index. There are 106 crossed identifications. For example, $50505+524288t$ reduces to $632+6561t$ after 19 steps on both arms.
* $2^{68}\nmid X(n)+1$. On the excluded binary class, write $x=X(n)$. The following three starts are again values of $X$.

$$
a=3359232(x+1)-38860,\qquad
b=3^{25}(x+1)/2^{19}-19177,\qquad
c=196608(x+1)-201868.
$$

The four meetings are
$$
T^{11}x=T^{20}a,\quad T^{77}(3a-2)=T^{49}(3b-2),\quad
T^{49}b=T^{84}c,\quad T^{29}(3c-2)=T^{13}(3x-2).
$$
Thus the original comparison fails precisely when an odd number of the three helper comparisons fail. They all leave the binary class and avoid the table. The number 68 measures input precision. The longest individual clock is 84.

[Combined.lean](Combined.lean) proves $\forall n,\ F_P(n)$ iff $\forall n,\ {\tt Required}(n)\to F_P(n)$. [Reduce.lean](Reduce.lean) makes the reduction executable. It recursively follows smaller indices, applies the three-way rule at most once, then drops all immediate mergers. The resulting list has length at most three. Every entry $k$ satisfies `Required k` and $k\le86526+3359232n$. All three children of the depth-68 rule actually survive the 24-step test. Their index increments in [Depth.lean](Depth.lean) are divisible by $2^{40}$. After 24 steps the two endpoints therefore retain fixed residues modulo $2^{16}$. At parameter zero their left-minus-right differences modulo $2^{16}$ are respectively 11074, 405 and 46385, by direct iteration. An empty list proves the comparison. Returning the original index leaves it open.

**Scale.** The optional [density check](quick.cpp) counts 3,703,742 direct merger classes out of $2^{24}$. Accounting for overlaps gives 22.0769245% of the unrestricted indices discarded by the three filters together, only 0.00090188 percentage points beyond the direct test. These numbers describe the input line. They do not measure progress through the conjecture or through Principia's already guarded active set. The table supplies explicit witnesses to the old minimality restriction, so its exclusions cannot be counted again as new active progress.

## What happens to the existing rank

For a rank $W$, `Below W P d` gives the comparisons at every valid address of strictly lower price. An address is active when some invariant predicate can satisfy those assumptions and fail there. That predicate can differ from `ReachesOne`.

[Stage.lean](Stage.lean) contains the main guarded result. `Promotion.Tail W` needs precisely the following public consequences.

| Hypothesis | Source in PowerOrbitTail |
|---|---|
| Active addresses have the form $B(n)$ | `keep` and division with remainder |
| Each active $d$ has $d\le W(d)$ | `shape` |
| No active $d$ has a smaller retained orbit match, including crossed matches | `minimal` |

Every $B(n)$ passes the five direct exclusions in the definition of `Keep`, proved by `Row314.keep`. By [Row314.at_rank](Combined.lean), none of the 352 table progressions can be active under these hypotheses. The 24-step mergers are also inactive for every rank. Only the depth-68 class can have active callers among the three exclusions.

Following the idea of priority bids in [PowerRayPrice](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerRayPrice.lean&raw=1), offer each $d$ its own key $3370881W(d)+1$. An old active excluded caller $v$ also offers $3370881W(v)$ to each of its surviving calls. Use the minimum key $k$, breaking ties by $k^2+\min(k,d)$. Every call is at most $3370881v$ physically. All calls leave the excluded set, so callers have no incoming bids. This construction is noncomputable because it quantifies over old activity.

The Lean statements give the following guarantees.

* `frontier` confines all activity to `Required`. Each new active comparison was previously active or comes from one of the three explicit families above with a genuinely active old source.
* `unique_sponsor` gives uniqueness of the source of any such bid. `floor_cost` and `separate` prove the physical price bound and distinct prices at active addresses.
* `remaining_iff` gives an equivalent pair of tasks. At old active addresses still required, prove the old implication under the old cheaper hypotheses. For each active source in the depth-68 class, handle its active children under **both** the old cheaper hypotheses at the source and the new cheaper hypotheses at the child. This is the precise residual problem.

For comparison, [Rank.lean](Rank.lean) raises the price of excluded addresses alone. It preserves old activity elsewhere and locates every new failure between an old failed comparison and one of its calls under the same predicate. [Reroute.lean](Reroute.lean) gives an exact image theorem for a one-helper change at depth 136. These are alternative ranks with different guarantees.

## What limits further progress

| Result | Evidence |
|---|---|
| [Earlier centre −142/17](Centre.md) on $82\bmod576$ | [Lean](Chain.lean) proves the two smaller helpers suffice everywhere on a binary neighbourhood. A paper argument with exact arithmetic bounds coverage by one smaller helper on a ternary subball by 53.36725%. The helpers are off that earlier row. |
| [Minimum growth for a single fixed list of affine helpers](Uniform.md) on $X(n)$ | Sharp maximum slopes of 84,934,656 for one helper, 18,874,368 for two and 3,359,232 for three or more. Lean checks the constructions. The lower bounds use exact enumeration and a paper proof. |
| [Minimum symbolic depth at this growth](Depth.md) | 68 with dyadic slopes and 70 with integral slopes. The lower bound is specific to the stated symbolic model. |
| [Helpers chosen separately for every input](Counting.md) | For arbitrarily large positive starts any same-line first meeting with helpers up to $256x$ requires logarithmically growing clocks. Paper proof and exact bounds for every depth. [Barrier.lean](Barrier.lean) checks an infinite family through 20 steps on both clocks independently. |

The earlier rational centre has a different binary prefix from the $7570$ line. Indeed $17B(n)+142$ is always $64$ modulo $128$, whereas the earlier construction requires divisibility by $2^{33}$. Its two helpers have smaller physical size. That fact alone does not make them cheaper under the project's rank. The most useful next test on the later line is whether the three promoted families can be paid under the two sets of hypotheses in `Promotion.Remaining`, or whether the original demand already rules out their source.

## Reproduction

Use a built Mathlib environment. The log here used Lean 4.32.0-rc1. The verifier resolves the paths in `LEAN_PATH` and compiles all local Lean modules and a generated audit in a clean temporary directory. It checks for unexpected axioms and compares the Lean and Python reductions on five inputs. From the Mathlib project root run

```sh
lake env python3 -B /absolute/path/to/row314/verify.py --density
```

The density computation alone adds a C++17 compiler requirement. Omit `--density` for the standard proofs and arithmetic checks. From the unpacked folder use the following for just the standard-library Python arithmetic and example reductions.

```sh
python3 -B verify.py --arith-only
python3 -B reduce.py 1 50505 237027025208049083895
```

The three outputs have lengths zero, one and three. [Verification.txt](Verification.txt) includes their exact values. [replay.py](replay.py) independently checks the physical progressions, the basin table and the suffix counts. The lower-bound scripts check the finite arithmetic behind the proofs. They do not formalize the arguments bounding omitted cases.
