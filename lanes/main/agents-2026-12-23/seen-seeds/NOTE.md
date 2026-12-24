# Seen seeds: closed sets with free letters and the relation "same seed"

23 December 2026, Claude lane (Opus 5.6). Grades: [Lean] is in a library module, [computation] was run, [hand] is argued here only, [open] is not known to me. Not audited. No existing module is changed, except two rows (`frl`, `fro`) in the table of `RoadCrossRootMainBench.lean`, as allowed. Relation and closure were committed as text (`CLOSURE.md`, commit fed99f6) before the patterns and were not changed afterwards.

A letter is ω^(ω^f); a letter with the seed κ is κ^(ω^f), f < ω^ω. The marks are the letters with f < ω and without a seed.

## 1. Wrong, weak or missing

1. **The level says nothing about the measure.** What the patterns now see is the number of seeds, up to "infinitely many" (`sds_shows`) [Lean], that is, how long the iteration is. See section 7.
2. **The relation is not new structure on N(X).** It is defined from the order and the powers by marks, by an existential statement about points outside the finite set. The maps that carry copies to copies are the same as before (`sds_same_maps`) [Lean]. New is only what a finite pattern can say.
3. **Recovery is still partly by definition**, as for `frl`: the embeddings are the class `Move`, which was found from the patterns. Nothing in this target makes the exponents u(i) more natural.
4. The new relation is said on points, but the power by a mark inside it (`PwT`) is defined on names, as in `product-level`.
5. The class of patterns is again given by a program that reads names (`CPs`); a list of axioms on the facts alone is [open]. 0, 1, ω are required, so conditions B and C fail for all finite sets (`sds_not_types`, `sds_not_omit`) [Lean].
6. The constants are the same as for `pcl` and `frl`: the points without seeds (`sds_const_iff`) [Lean].
7. No strength, no use in a proof, no moving maps, no functions F.

## 2. The relation (question 1)

Taken: **"the letters x and y have the same seed"**, number 7, added to the seven relations of `frl`:

> `Sm x y`: there is a mark m with x ≤ y^m and y ≤ x^m.

- `sm_let` [Lean]: for letters with names this means equal seeds, or no seed in both. Reason: x^m ≥ y and y^m ≥ x say f ≤ g + ω^j and g ≤ f + ω^j, so f and g lie in one interval of length ω^ω.
- `sm_seed` [Lean]: a letter x has a seed iff not `Sm x ω`. ω is in every closed set, so "x has a seed" comes with it and is not added.
- "x has a seed" alone was not taken: it does not separate two letters that both have a seed, so I expect that it can only tell whether X is empty [hand, not checked]. The filter is not used, and no definition through names was needed.

## 3. The maps (question 2)

**Still exactly `Move`** (`sds_recover`) [Lean]: h: X → Y strictly increasing and any exponent u(i) for each seed. The relation follows from recovery: a map that keeps the true facts of +, · and powers by marks keeps "same seed", true and false (`move_rels`).

How far the patterns of `frl` could already say it [Lean]:

| Statement | Name |
|---|---|
| If p, q have the same seed, some pattern of `frl` with places for p and q forces it in all copies in all worlds | `frl_forces` |
| **No pattern of `frl` forces two letters to have different seeds**: each has a copy, in every world, in which all letters are in the relation | `frl_never_apart` |
| In every world with two seeds, {0, 1, ω, κ, κ'} and {0, 1, ω, κ, κ^(ω^ω)} have the same facts of `frl` and differ in the new relation | `same_new` |

So exactly the negative facts are new.

## 4. Least copies (question 3)

**They exist for all closed sets** (`names_leastS`, `sds_least`) [Lean], in every world where the pattern occurs. The letters fall into classes with the same seed. The class of ω has no seed; the n-th other class gets the n-th seed. Inside a class the first letter gets the exponent 0, and the others are chosen from left to right as for `frl`, with lower bounds only from the same class (`gS_greedy`).

Proof: the choice from left to right with one more case, a new beginning (`greedy'`). At a new beginning the letter is no power of an earlier one, shares no power with an earlier one, and its value lies above all earlier values + ω^j; the last point holds because the intervals of the seeds are ordered.

The same names give the least copy in all worlds, and one primitive recursive test compares them (`sds_test`, `sds_uniform`).

## 5. Occurrence (question 4)

Let nS(D) be the number of classes of letters of D other than the class of ω. It is primitive recursive (`nS_primrec`).

- **D occurs in N(X) iff X is infinite or has at least nS(D) elements** (`sds_occurs`) [Lean].
- Every n is nS(D) for some D, the pattern of ω and n seeds (`sds_count`) [Lean].
- All patterns of N(X) occur in N(Y) iff Y is infinite, or X is finite and |X| ≤ |Y| (`sds_shows`) [Lean].

So the weakness of `frl` (`frl_occurs`, `frl_seedless`) is gone. Unlike in `pcl`, the closed sets with κ^ω and without κ are included, and copies are not only renamings (section 6).

## 6. The level `sds` (question 5)

For every regular uncountable θ and every well-order X; no large cardinal is used and no theorem has a hypothesis that needs one.

| Part | Name [Lean] |
|---|---|
| Copies = finite closed sets, one pattern each, same pattern iff isomorphic for the eight relations, also between worlds | `sds_rep` |
| Five parts of the test | `sds_passes` (`sds_occ`, `sds_uniform` ×3, `sds_recover`) |
| Second score | `Passes.front` |
| Common worlds; finite language (eight symbols); F; W | `sds_common`, `sds_lang`, `sds_few`, `sds_lies` |
| B for closed sets | `sds_types` |
| B and C for all finite sets | **no**: `sds_not_types`, `sds_not_omit` |
| Pattern of the least closed set, whether D is a pattern, names of the least copy | primitive recursive: `patS_primrec`, `cps_primrec`, `nmS_primrec` |
| Copies = choices of letters with the facts of D on letters | `cop_charS` |
| A pattern with a seed and a power whose copies are not images of one copy | `sds_not_rigid`: {0, 1, ω, κ, κ^ω, κ^(ω^3)}; κ^(ω^4) in place of κ^(ω^3) is another copy |
| Results together | `sds_all` |

Comparison of the three levels of closed sets:

| | `pcl` | `frl` | `sds` |
|---|---|---|---|
| Relation besides order, +, ·, two kinds of indecomposable points, powers by marks | closed letter | x = ω | x = ω, same seed |
| Embeddings | renamings | `Move` | `Move` |
| Copies are images of one copy | yes, if a term with an exponent occurs | no | no |
| Occurrence counts seeds | yes | no | yes |

Examples [computation] (`scratch/ExSds.lean`), least copies of the least closed set around the given points, without 0, 1, ω:

| Points | nS | least copy in `sds` | least copy in `frl` |
|---|---|---|---|
| κ_3^(ω^3), κ_3^(ω^(ω^2)), κ_8^(ω^ω) | 2 | κ_0, κ_0^(ω^2), κ_1 | ω^(ω^2), ω^(ω^4), ω^(ω^6) |
| κ_3, κ_8, κ_8^ω | 2 | κ_0, κ_1, κ_1^ω | ω^(ω^2), ω^(ω^4), ω^(ω^5) |
| κ_3^ω + κ_3·2 | 1 | κ_0, κ_0^ω, κ_0^ω + κ_0, κ_0^ω + κ_0·2 | ω^(ω^2), ω^(ω^3), their sums |
| ω^(ω^2) | 0 | ω^(ω^2) | ω^(ω^2) |

## 7. What does the level say about the measure that `clos` does not say? (question 6)

**Nothing.** All statements are about the ordered set N(X) with sums, products and powers by marks, and N(X) is defined from the order X without the measure; the only number that the patterns read off is |X|, up to "infinite". Against `clos`, whose embeddings are the renamings of seeds on sums, new are products and powers by marks and copies that are not all renamings, and this is a statement on the arithmetic of N(X), not on the measure.

## 8. Checks

- Modules: `RoadCrossRootMainMeasSds{Greedy,Rel,Pat,Rep,Prog}`, `RoadCrossRootMainBenchSds{Def,Sub}`.
- Official build through `tools/build.sh`: exit 0 for all seven and `RoadCrossRootMainBench` (`scratch/build-summary-{0,1,2}.log`).
- Axioms: 209 declarations, only propext, Classical.choice, Quot.sound (`scratch/AxSds.lean`). No `sorry`, no `native_decide`.
- leanchecker: exit 0 on all seven modules and `RoadCrossRootMainBench`, peak 3.8 GB.
- Not empty: worlds exist for every well-order (θ = ℵ₁); every pattern has a copy (`cps_real`); every number of seeds occurs (`sds_count`).

## 9. Suggested changes to ROADMAP.md

- After the entry on `frl`: "With the one further relation 'the letters x and y have the same seed' (on points: x ≤ y^m and y ≤ x^m for a mark m) the maps are still exactly `Move`, least copies exist for all finite closed sets, and a pattern occurs iff X is infinite or has at least as many elements as the pattern has classes of letters with a seed (`sds_all`). The relation is definable, and the maps keep it without being asked (`sds_same_maps`); new is only that a finite pattern can say that two seeds are different (`frl_never_apart`, `same_new`)."
- In bold, with it: "**The level says nothing about the measure: the patterns see only the number of seeds.**"
- A row `sds` for the table in `RoadCrossRootMainBench.lean`, if wanted: `sds_occ`, `sds_uniform` ×3, `sds_recover`, `Passes.front`. I did not add it, because only `frl` and `fro` were allowed.

## 10. Next target

I propose to stop adding relations on N(X). The levels `clos`, `pcl`, `frl`, `sds` answer the same question four times, and none speaks about the measure. Two possible continuations:

1. **A list of axioms for the patterns of `sds`** (section 1, point 5): replace the program `CPs` by conditions on the facts, so that the representation theorem no longer refers to names. This is finite combinatorics, and it can fail.
2. **A statement in which the measure is used**: for which definable sets of points of N(X) is membership decided by the pattern and the filter, for example "the set of α < κ_0 such that a given fact holds with α in place of κ_0 is in U"? For one normal measure this is Łoś for these relations. It has to be compared with `measure-names` first, because it may already be there.

I would take 2 if the comparison leaves something, else 1.
