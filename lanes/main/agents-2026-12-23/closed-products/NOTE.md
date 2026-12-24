# Closed sets for order, sums and products: the patterns as all finite closed sets

23 December 2026, Claude lane (Opus 5.6). Grades: [Lean] is in a library module, [computation] was run, [hand] is argued here only, [open] is not known to me. Not audited. No existing module is changed, except one row (`prd`) in the table of `RoadCrossRootMainBench.lean`, as allowed. The closure was committed as text before the calculus (`CLOSURE.md`, commit b6ce795) and was not changed afterwards.

## 1. Wrong, weak or missing

Nothing in `CLOSURE.md` turned out wrong. Weak:

1. **The copies are little more than renamings of seeds.** If a pattern has a term with an exponent, all its copies in all worlds are images of one single copy under embeddings (`pcl_rigid`) [Lean]. The only other copies come from sets in which every letter is closed: there ω may be exchanged for a seed (`pcl_free`) [Lean]. In general a copy is an increasing choice of closed letters and nothing else (`cop_char`). So least copies are easy here, and this is a property of the language: "closed letter" and x^m = y fix everything between two closed letters.
2. **The class of patterns is described through names.** `CP D` says: read a name for each place from the facts, compute all facts of these names, and D must be that list; in addition the closure condition `Sh D` on the facts. This needs no search for a copy (better than weak point 1 of `closed-sets`), but it is not a list of axioms on D alone. Such a list is [open].
3. **x^m = y is defined on names of letters** (`PwT`, from `product-level`), not as a definable function of the iterate; that it is exponentiation almost everywhere is `pw_val` there. The closure rule for powers is only as natural as this relation.
4. **0 and 1 are required**, as in `closed-sets`. So `Types` and `Omit` fail for all finite sets ({0} is no copy).
5. **Points without seeds are constants**, and they are the only ones (`pcl_const_iff`) [Lean].
6. **Relation 5 is not the one of `prd`.** There it is "closed" for any point; here "closed letter" (indecomposable for sums, for products, and closed). So `pcl` is not literally a part of `prd`. The other six relations are the same.
7. The statement of `closed-sets` that the minimal copies of arbitrary patterns are parts of least copies of closed sets (`clos_names`) has no counterpart here: there is no level of all patterns with products to compare with.
8. No strength, no use in a proof, no moving maps, no functions F.

## 2. The closure

Points of the iterates of (order, +, ·) on a regular uncountable θ along a well-order. `Cl S` (`RoadCrossRootMainMeasPclDef`): 0, 1 in S, and with p in S

- `LastA`: a and b, if p = a + b, b indecomposable for sums, a least;
- `LastM`: q and l, if p is indecomposable for sums, p = q·l, l a letter, q least;
- `LastP`: x and m, if p = x^m, m a mark, x the least letter.

**ω, ω^ω, ω^(ω^ω).** Marks are letters and are taken apart by the same rule, ω^(ω^(j+1)) = (ω^(ω^j))^ω. Hence ω belongs to every closed set that has a letter which is not closed (`omega_in`). It is not forced otherwise: {0, 1, κ} is closed. ω^ω and ω^(ω^ω) are **not** forced: the least closed set around κ^ω is {0, 1, ω, κ, κ^ω} (`no_omega_omega`) [Lean]. In `prd` they were needed only to recognise ω; in a closed set ω is recognised as the only closed letter x for which x^x occurs (`om_of`), or as the least closed letter. The pattern `omP` of `omega_needed` is not the pattern of a closed set [hand].

**Least closed sets.** Every finite set lies in a least closed set, which is finite (`exists_hull`, `hull_least`), and `hull` is primitive recursive on names (`hull_primrec`). Example [computation, `scratch/ExPcl.lean`]: for κ^(ω^ω)·ω + 1 it is 0, 1, ω, ω^ω, κ, κ^(ω^ω), κ^(ω^ω)·ω, κ^(ω^ω)·ω + 1.

## 3. Theorems

All for every regular uncountable θ and every well-order; no large cardinal.

| Part | Holds | Where |
|---|---|---|
| A set is a copy of a pattern iff it is finite and closed; only one pattern; same pattern iff isomorphic, also between worlds with different θ; copies are listed in increasing order; every pattern occurs if the index order is infinite | yes | `pcl_rep` |
| The five parts of `Passes` | yes | `pcl_passes` |
| One primitive recursive comparison for all worlds | yes | `pcl_test`, `pclTest_primrec` |
| Least copies for **every** closed set that occurs | yes | `least_copy` |
| Common worlds; seven relations, finite language | yes | `pcl_common`, `pcl_lang` |
| F (`Few`), W (`Lies`) | yes | `pcl_few`, `pcl_lies` |
| B for closed sets | yes | `pcl_types` |
| B (`Types`), C (`Omit`) for all finite sets | **no** | `pcl_not_types`, `pcl_not_omit` |
| The pattern determines all facts of each choice of its places | yes | `pcl_sub` |
| The facts of a set determine its closed set | **no**: {3} and {4} | `pcl_hull_differs` |
| Constants = points without seeds | yes | `pcl_const`, `pcl_const_iff` |
| Pattern of the least closed set from names, primitive recursive | yes | `pat_primrec`, `pat_cp`, `pcl_all` |

Point 5 of the task (least copies fail for some closed set) does not arise: they never fail, and the closure needs no repair. The example is {3} and {4}, not {2} and {3} as in `closed-sets`, because 2 is indecomposable for products and 3 is not.

## 4. Proof idea

A term is a closed letter with a list of exponents. A map that moves the closed letters in increasing order, and fixes ω if exponents occur, keeps all seven relations (`tsx_G`). Conversely, in a copy of a pattern the names can be read place by place from the facts, because each place is 0, 1, a closed letter, or built from two earlier places (`read`). The numbers of the closed letters are their numbers in the order, so a copy is given by an increasing choice of closed letters (`cop_char`). The least choice is ω and the first seeds (`exists_low`). Two least copies use the same letters, so names are compared once for all worlds. A pattern occurs iff the world has enough closed letters (`occ_bd`). Recovery is `four_iff` of `product-level`, applied to the least closed set around three points. Common worlds are `prd_common`, F is `OfLang.few`, the way from constants to names is `no_seed`; these are cited, not copied.

## 5. Modules and checks

`RoadCrossRootMainMeasPcl` + `Name` (normal forms), `Def` (closure, hull), `Rel` (relations, moves), `Pat` (patterns, reading), `Rep` (representation, least copies), `Prog` (programs); `RoadCrossRootMainBenchPcl` + `Def` (level), `Sub` (subsets, constants, renamings).

- Official builds, exit 0: `scratch/build-summary-1.log`, `-2.log`, the latter with all eight modules and `RoadCrossRootMainBench`.
- Axioms (`scratch/AxPcl.lean`, `.log`): 298 declarations, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`; small finite facts by `decide +kernel`.
- leanchecker: exit 0 on all eight modules and on `RoadCrossRootMainBench` (`scratch/kernel1.log`).
- Hypotheses: `pcl_free` needs a world with a seed, the last part of `pcl_rep` an infinite index order; both exist for every θ. `pcl_rigid` needs a term with an exponent; the pattern of κ^ω has one.

## 6. Decision 7

The representation theorem for an independently specified kind of finite closed structure is there, for order, sums and products. The specification is on points only and was filed first. Whether weak points 1 and 2 are acceptable is for the coordinator to decide. In particular point 1 says that this theorem carries less information than for a language in which copies are not all renamings.

## 7. Proposed text for ROADMAP.md

> **Closed sets with products, one measure** (`pcl`, `RoadCrossRootMainBenchPclDef`, `BenchPclSub`) [Lean, not audited]. The patterns are the patterns of the finite sets of points that contain 0, 1 and with each point its last parts for sums, for products and for powers by marks. The closure is stated on points and was filed before the calculus. The copies are exactly the finite closed sets, one pattern each, the same pattern iff isomorphic for the seven relations, also between worlds (`pcl_rep`). The level passes `Level.Passes` for all regular uncountable θ and all well-orders and has `Few`, `Lies`, common worlds and a finite language; `Types` holds for closed sets only. Least copies exist for all closed sets. ω is forced only by letters that are not closed, ω^ω and ω^(ω^ω) are not forced. Weak: as soon as a power occurs, all copies are images of one copy under embeddings (`pcl_rigid`), so the patterns see little more than names; the class of patterns is given by a program that reads names, and a list of axioms is open; constants are exactly the points without seeds (`pcl_const_iff`). No strength, no use in a proof, no moving maps. Note: `lanes/main/agents-2026-12-23/closed-products/NOTE.md`.

A row for the table in `RoadCrossRootMainBench.lean` (not added): closed sets with order, sums, products and powers by marks, `pcl`, in `RoadCrossRootMainBenchPclDef`.

## 8. Next target

Axioms for the patterns with products: a list of conditions on the facts alone that is equivalent to `CP`, after `closed-axioms` has settled the case without products. Alternatively the same closure without the relation "closed letter", to see whether copies that are not renamings then appear and whether least copies survive; this would answer weak point 1.
