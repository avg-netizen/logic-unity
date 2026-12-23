# Decomposed patterns pass the test; a direct program for their least copies

Agent: Claude (Opus 5.6), subagent, 23 December 2026. Modules `RoadCrossRootMainBenchExp{Def,Lang}.lean` (namespace `MainBench`) and `RoadCrossRootMainMeasNf{Ord,Name,Prog,Right,Form,Ex}.lean` (namespace `MainMeasNf`).

**Status.** All three parts are done [Lean]. (1) The decomposed patterns with order, sums and all maps x ↦ x·ω^(ω^j) pass all five parts of `Level.Passes`, along all well-orders of the indices; no finite order is an exception. (2) The least copy is computed directly, with the maps, without any search and without going back; two names are compared by it, and each point along ω has one normal pattern. (3) A pattern with a copy along some order has one along every order with at least as many elements as it has points called closed, so n are enough for n points; this number is the right one.

## 1. Wrong, weak or missing, first

- **`Passes` does not judge the copies** (audit 26). The copies here are tuples with signed facts in a fixed list of relations, one relation x·ω^(ω^j) = y for each j. The list is infinite: `decomp` is not a level of a finite language (`decomp_not_lang`). It even has patterns with exactly one copy, 1 and ω^(ω^j), for every j (`powD_copy`), so constants enter through these relations. With j < N the level is one of a finite language and fails exactly `Recover` (`decompN_four`, `decompN_not_recover`).
- **The level has decomposed patterns only.** For all patterns with sums `Least` stays false (`sums_not_least`, `order_needed`).
- **Not every point of a world is the value of a name.** A name reaches only seeds among the first ω indices. Along ω every point is the value of a name (`npat_least`). `Recover` speaks of all points and does not need this.
- **What is primitive recursive.** Proved for the comparison (`directTest_primrec`), because it is the same function as the earlier comparison by search. For the tuple `direct D` itself no such proof is given; it is a total Lean function that is run, and it names the same points as `leastOf`, which is primitive recursive (`direct_leastOf`).
- **No bound for the running time is proved.** Coefficients are written in unary: a chain of doublings c = b + b, d = c + c, … gives names of exponential length.
- **The normal pattern is not small.** It lists all facts about the closure of the name and its seeds: 5 points and 875 signed facts for ω^(ω) (with repetitions, because unused places of a code are not fixed). It is canonical, not minimal.
- **The examples are computations**, run by the compiled evaluator at each build (`#guard`), not proofs in the kernel. The correctness theorems do not depend on them.
- `finite_bound` is for arbitrary patterns, but it speaks of copies only. For patterns that are not decomposed, occurrence is still decided by the old search (`Occ`), and there is no least copy in general.
- The old test `IsFull` repeats work in each round and is slow from about 7 points on; `fullB` is a fast one with the same answer (`fullB_iff`).
- No hypothesis needs a large cardinal: θ is any regular uncountable cardinal with the club filter. One normal filter; no membership, no moving maps, nothing on strength.

## 2. The level `decomp`

| | |
|---|---|
| patterns | codes D with `IsFull D`: every point is built from 0 and indecomposable points by sum facts of D, and the order of any two different indecomposable points is a fact of D |
| worlds | `Iterate`: a regular uncountable θ and any well-order I, also finite or empty |
| points | all points of the iterate of (θ, order, addition) along I |
| copies | tuples with the signed facts of D (`Cop`) |
| embeddings | maps g with g(pt L) = pt(L with σ applied to the seeds), σ : I → J increasing. For one θ these are the maps `ext` (`emb_iff`) |

| Part | Theorem | From |
|---|---|---|
| Occ | `decomp_occ` | `occFin_primrec` for finite I, `occ_infinite` for infinite I |
| Least, Compare, Agree | `decomp_uniform`: one test for all worlds | finite I: the least copy along ω uses the first \|I\| seeds only and is pulled back (`world_least`); infinite I: `least_agree` |
| Recover | `decomp_recover` | `ty_full` and `rigid`: the pattern of all facts of a closure is decomposed, and its copies are the shifts; also between different θ, and for empty I |
| all five | **`decomp_passes`** | |
| second score | `Level.Passes.front` | |
| Common | `decomp_common` | |

**The question about finite orders**: no part fails. The bound rb n was a bound of the old proof for occurrence, not for least copies; Agree asks only about patterns that occur in both worlds.

`Level.sub`, `sub_four`: a level with fewer patterns inherits the first four parts, not Recover.

## 3. The direct program

`direct D`, for a decomposed D:
1. **Ranks** (`rkp`): the indecomposable points are sorted by the order facts of D.
2. **Words** (`wrds`): each point is a sum of seeds in normal form, seed i for rank i, by the sum facts.
3. **Conditions** (`dta`) on the exponents e_0 < e_1 < … of the ranks (the point is ω^e): equations e_c + ω^j = e_d and their negations, from the facts x·ω^(ω^j) = y at the leading terms; e_d a multiple of ω^ω or not ("closed"); e_d = 0 or not ("1").
4. **Gaps** (`gaps`): lower bounds e_c + ω^i ≤ e_f that hold in every solution, found from the last rank down by three rules.
5. **Values** (`vals`), from the first rank up: by an equation if there is one; else the next multiple of ω^ω for a closed point; else the first value above the last one and the gaps that is not forbidden.
6. The values are put into the words, and the facts are tested once (`IsCp`).

The rules for gaps:
- c' < c < d, e_c + ω^j = e_d, e_c' + ω^j ≠ e_d: then e_c' + ω^j ≤ e_c.
- e_c' + ω^j ≤ e_f, e_b + ω^i = e_f, i < j, c' < b: then e_c' + ω^j ≤ e_b.
- e_c' + ω^i ≤ e_f, c' < c < f < d, e_c + ω^j = e_d, j ≤ i: then e_c' + ω^i ≤ e_c.

**Proof idea** (`grd_sol`). Let e be any solution and g the computed sequence. By induction on f: g_f ≤ e_f; g_f stays below g_c + ω^j if an equation e_c + ω^j = e_d with d > f is still to come; the gaps hold for g; g increases. Everything rests on one law: if a ≤ b < a + ω^j then b + ω^j = a + ω^j. So whether two sums agree depends only on the powers and on the gaps, not on the values. A forbidden value is never needed: if e_f = g_c + ω^i for a denied equation, then e_c would lie between g_c and g_c + ω^i, and e_c + ω^i = e_f after all.

Without the maps steps 3 to 5 become the rule of `greedy`: the next possible exponent of the kind.

| Theorem | Content |
|---|---|
| **`grd_sol`** | if a system has a solution, the greedy sequence is a solution and lies below every solution |
| `gaps_rules`, `gaps_sound`, `vals_grd` | the program computes the gaps and the greedy sequence |
| `copy_words` | ranks and words describe every copy: one increasing sequence of exponents gives it |
| **`cand_right`** | if D has a copy x along ω, the computed tuple is a copy and lies below x |
| **`direct_iff`**, `direct_none` | the program finds the least copy exactly if there is a copy |
| **`cmpD_iff`** | the comparison of two names is right |
| `directTest_eq`, `direct_tests` | it is the same function as the test by search, and right in every world of `decomp` |
| `fullB_iff` | a fast test for decomposed patterns |

## 4. Normal patterns

`npat L`: the pattern of all facts about the closure of the name L and the seeds up to its last one, with j up to the powers that occur; the point is number 0. `nform D a`: the normal pattern of the point a of D, by the direct program.

| Theorem | Content |
|---|---|
| `npat_full`, **`npat_least`** | it is decomposed, and its least copy has the value of L at 0; so every point along ω has a normal pattern |
| **`npat_iff`** | npat L = npat L' iff L and L' name the same point |
| **`nform_iff`** | two pointed patterns name the same point iff their normal patterns are equal |

## 5. Finite orders

| Theorem | Content |
|---|---|
| `direct_fin` | D has a copy along m elements iff `direct D` uses only seeds below m |
| `seeds_bound` | the least copy uses at most as many seeds as D has points with a positive fact "closed" |
| **`finite_bound`** | any pattern, decomposed or not, with a copy along some order has one along every order with at least k elements, k the number of its points with a positive fact "closed"; k ≤ n (`nclosed_le`) |
| `finite_sharp` | n closed points above 1 in increasing order have a copy along J iff J has at least n elements |

Proof of `finite_bound`: the pattern lies in a decomposed one (`in_closed`); there the facts "closed" that the given pattern does not have are left out. It stays decomposed, because these facts are not used for that, and its least copy needs only k seeds. This replaces the argument by hand in section 6 of the note of measure-calculus-4.

## 6. Evaluated examples

From `MeasNfEx`; the whole module is checked in two to three seconds. "chain a < b < …" means: indecomposable, in this order. κ0 < κ1 are the seeds.

| | Pattern | `direct` |
|---|---|---|
| e1 | a ≠ 0 closed | 1 |
| e2 | a ≠ 0 closed, not 1 | κ0 |
| e3 | chain a < b < c | 1, ω, ω^2 |
| e4 | chain a < b < c < d; b, d closed | 1, κ0, κ0·ω, κ1 |
| e5 | chain a < b; b + a = c, c + c = d, a + b = b, e + e = e | 1, ω, ω + 1, ω + ω + 1, 0 |
| e6 | chain a < b; b + a = a | no copy |
| m1 | chain a < b < c < d; a·ω = b, b·ω^ω = c, c·ω^ω = d | 1, ω, ω^ω, ω^(ω·2) |
| m2 | chain a < b < c; a·ω = c | no copy |
| m3 | chain a < b < c; a·ω^ω = c | 1, ω, ω^ω |
| m4 | the same, b closed | no copy |
| m5 | chain a < b < c; b·ω^ω = c, a·ω^ω ≠ c | 1, ω^ω, ω^(ω·2) |
| m6 | chain a < b < c < d < e; b·ω^ω = d, c·ω^(ω^2) = e, a·ω^(ω^2) ≠ e | 1, ω^(ω^2), ω^(ω^2+1), ω^(ω^2+ω), ω^(ω^2·2) |
| m7 | chain a < b; a·ω ≠ b, a·ω^ω ≠ b | 1, ω^2 |
| m8 | chain 1 < a < b < c < f; a, b closed; b·ω^ω = c, c + b = d, d + a = e, e·ω = f | 1, κ0, κ1, κ1·ω^ω, κ1·ω^ω + κ1, κ1·ω^ω + κ1 + κ0, κ1·ω^(ω+1) |
| m9 | chain a < b; a·ω^ω = b and a·ω^(ω^2) = b | no copy |

m5 and m6 show the use of the gaps: from below alone one would take b = ω. m8 needs two indices, m6 none. The point ω^ω of m1, m3 and m5 has one normal pattern.

`scratch/SanityNf.lean`: 88 patterns made from all facts of a closure by leaving out facts by a pseudo-random rule; each time the program found a tuple, and it lay below the closure [computation].

## 7. Checks

- Scratch checks of all eight modules: 0 errors, 0 warnings. No `sorry`, no `native_decide`.
- `scratch/AxNf.lean`: 389 declarations, no axioms but propext, Classical.choice, Quot.sound.
- Official builds and kernel replay: `build.sh` for the level (4031 jobs), for `Ord` to `Right` (3698 jobs) and for all eight modules (4037 jobs), EXIT 0 each time (`scratch/build-summary-{1,2,3}.log`); `leanchecker` on all eight modules, two at a time through `bigrun.sh`, exit 0, highest memory 4273 MB (`scratch/kernel.log`).

## 8. Suggestions for ROADMAP.md

- Line on one measure: "Decomposed patterns with order, sums and the maps x·ω^(ω^j), one relation for each j, pass all five parts of the test, along all well-orders of the indices (`decomp_passes`); with a bound for j only recovery fails. Their least copies are computed directly, without a search (`direct_iff`), names are compared by them, and each point along ω has a normal pattern (`nform_iff`). n indices are enough for every pattern on n points (`finite_bound`). The relations are infinitely many; `Passes` does not judge this choice."
- Table of levels in `RoadCrossRootMainBench.lean`: a row `decomp` with `decomp_occ`, `decomp_uniform` (three times), `decomp_recover`, `Passes.front`.

## 9. Next target

1. A small normal pattern: only the sums, the order of the indecomposable points, the equations between neighbours in an exponent and the closed points. `direct` can test such a pattern; to prove is that it has the same least copy.
2. Arbitrary patterns by the direct program: try the finitely many ways to decompose the points, and list the minimal copies. This would replace the search in `Occ` and `minCop`.
3. The proof that `direct` is primitive recursive, with coefficients in binary for a bound of the running time.
4. Then the moving maps together with sums, first one moving map.
