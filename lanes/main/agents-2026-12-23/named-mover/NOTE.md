# named-mover: levels in which the pattern names a map of the world

Date 2026-12-23/24. Continues `../mover-rep/NOTE.md` (level `mrp`, closure `Cl`) and `../mover-maps/NOTE.md` (`nam`, `nam_not_agree`). Modules in `lean/LogicUnity/CrossRepo/`: `RoadCrossRootMainBenchNmv{Sys,Lift,Inf,Red,Level,Rule,Iff,Ext}.lean`, namespace `MainBenchMrp`. All maps are maps of the indices.

**Answer.** Take one strictly increasing map S of the ordinals and let every world α use S on its points (`fam S`). Then all worlds agree iff every pattern that occurs has a least copy (`fam_agree_iff`, every S). For the maps that work term by term on normal forms, ω^a + ω^c + … ↦ β + ω^(h a) + ω^(h c) + …, with β < ω^ω and h : ℕ → ℕ strictly increasing (the identity on exponents ≥ ω), least copies always exist, and **the level passes the five parts iff h is computable** (`nmv_passes_iff`). This contains ξ ↦ β + ξ for β < ω^ω and ξ ↦ ω·ξ. Here the named map carries information of its own (`info_iff`).

## Weak, missing, open

1. **The iff is for one kind of map**, those with a rule on exponents. For arbitrary S the condition for least copies is open. They can fail: `spike_not_least`.
2. **Only one map for all worlds** ("coherent" families: s_α is S on α). For families whose movers do not fit together there is only the example `nam_not_agree` from `mover-maps`; no theorem says which such families agree.
3. **The shift of a stage ξ ↦ β + ξ is covered for β < ω^ω only** (`mv_add`). For larger β I expect the same with infinite constants in the systems [hand, not checked]. The stages of an iterate can have larger β.
4. **The first point of a copy must be 0.** I added this condition; without it the value at the first point is a free sum of powers and my systems do not describe it. So closed sets contain 0, and `Types` and `Omit` fail already for that reason (`fam_not_types`, `fam_not_omit`).
5. **Patterns say S x = y, never S x ≠ y.** `Lies` fails for ω·ξ (`mul_not_lies`). Whether it holds for other maps, for example 1 + ξ, was not proved. Patterns with negative facts were not examined.
6. `nmv_compare_iff` is for worlds α ≥ ω^ω. The program exists for each computable h, but is not obtained uniformly from a program for h: the proof distinguishes whether the distances h k − k stay bounded. It is computable, not shown primitive recursive, and was not run on an example.
7. The closure `ClS` (question 2) is a choice. The copies need only `Cl` and 0. I did not prove that patterns say more about `ClS`-closed sets.
8. Nothing is proved about iterates of a measure for these levels. No large cardinal is used anywhere. No strength bounds, no use in a proof, no second reader, no comparison with the literature, no novelty claimed.

## The questions

**1. Which families.**
- `fam_agree_iff`: for every S, all worlds agree iff all worlds have least copies. Reason: the worlds are initial segments of each other with the same S, so a copy in α is a copy in every longer world.
- `fam_recover`: for every S the maps that keep copies are the embeddings of `mrp` that keep 0 and S.
- `nmv b h` is the level of `mv b h` (β is the sum of the ω^(b i)). `nmv_least`, `nmv_agree`: least copies and agreement for every strictly increasing h, computable or not. `nmv_uniform`, `nmv_occ`: for computable h one program compares the names in all worlds, and in each world occurrence is decidable.
- `rule_of_compare`: a program that compares the names in one world α ≥ ω^ω gives a program for h. So `nmv_compare_iff` and `nmv_passes_iff`. This is the counterpart of `compare_iff_rule` for fixed sets.
- **Passes**: `mv_one` (1 + ξ), `mv_add` (β + ξ, β < ω^ω), `mv_mul` (ω·ξ) are of this kind, with computable h.
- **Fails, only the program is missing**: `nmv_fails`, a strictly increasing h that is not computable (`exists_not_computable`); the least copies exist and all worlds agree.
- **Fails, no least copies**: `spike`, x ↦ ω^x + 1 except that ω^2 + ω and ω^3 + 1 go to ω^x. The pattern "ω^v, ω^u, ω^u + ω^v, and S takes the last one to a power" has the copies (v, u) = (1, 2) and (0, 3) and none below both. So its worlds do not agree (`spike_not_agree`).

**2. Information and closure.**
- `info_iff`: some pattern of `nmv b h` has a copy, and another tuple that is a copy of the structure without the map but not of the pattern, iff the map is not the identity. In `mmp` this never happens (`mmp_expand`).
- `fam_exact`: the copies are exactly the finite sets that are closed under stops (`Cl`) and contain 0 (or are empty); one pattern records all facts S x = y between the points.
- Closure under application is impossible for finite sets with a point that moves (`app_fixed`). In its place: (a) application in part: finitely many points and their images lie in a copy in a longer world, and the pattern names S at these points (`fam_part`, every S). (b) **Closure under preimages**: `ClS`, closed under stops, with 0, and with S x also x. For the maps `mv b h` every finite set has a least closed superset, and it is finite (`exists_hullS`); such a set is a copy with all facts of S recorded (`clS_copy`).

**3. Table for ξ ↦ ω·ξ and ξ ↦ β + ξ, β < ω^ω.**

| requirement | state |
|---|---|
| `Passes`, all ordinals | met (`nmv_passes`) |
| `Few` | met (`fam_few`, every S) |
| `Common` | met (`fam_common`, every S) |
| `Types` | not met (`fam_not_types`) |
| `Omit` | not met (`fam_not_omit`) |
| `Lies` | not met for ω·ξ (`mul_not_lies`); open for β + ξ |
| closure from the intended structure, finite closed sets | met, if `ClS` is accepted (`exists_hullS`) |
| finite closed sets represented | met (`fam_exact`, `clS_copy`); that two sets are copies of one pattern iff isomorphic was not written out |
| the maps carry information | met, unless the map is the identity (`info_iff`) |
| what restriction preserves | not examined |
| embeddings with a description of their own | met (`fam_recover`) |
| comparison under iteration | open |
| strength bounds from both sides | open |
| use in a proof | open |

## Proof ideas

- A copy that starts at 0 is given by the exponents V 0 < V 1 < … of its steps (`copyz_iff`). S(x i) = x j compares two normal forms term by term (`sums_eq`, `pair_iff`): a finite system with conditions h(V a) = V b, V a = n, n ≤ h(V a) (`sys_iff`).
- The solutions of such a system are closed under the minimum, so there is a least one (`solo_least`), for every strictly increasing h.
- Program: the unknowns from some place on are infinite; there h is the identity, so they are ω, ω + 1, … (`join_least`: take as many finite ones as possible). For the finite ones a bound is needed. If h k − k is constant from some point on, large solutions can be moved down by 1 (`bound_const`). Otherwise there is a stretch without values, and the values above it can be placed anew on orbits of h far up (`exists_theta`, `bound_free`).
- `rule_of_compare`: for large n the pattern 0, 1, ω, …, ω^n, S(ω^n) has a least copy that ends in ω^(h n); compare with the plain patterns that end in ω^m.
- `exists_hullS`: stops between two sums are partial sums of the larger one (`stp_prefix`); preimages have no more terms, with exponents from a finite set closed under preimages of h (`back_finite`).

## Checks

Official build of the eight modules: EXIT 0, 4043 jobs (`scratch/build-summary.log`). Axioms: 201 declarations, only propext, Classical.choice, Quot.sound (`scratch/AxNmv.lean`, `AxNmv.log`). leanchecker: all eight modules, exit 0 (`scratch/kernel-summary.log`). No `sorry`, no `native_decide`. No existing module changed. No safeguard stop. No pattern contains a relation x + y = z.

## Suggested text for ROADMAP.md

After the text on `mmp`: If the pattern names a map S of the indices that is the same for all worlds, all worlds agree iff every pattern that occurs has a least copy (`fam_agree_iff`); this can fail (`spike_not_least`). For the maps that act on the exponents of normal forms by a strictly increasing h : ℕ → ℕ and add a fixed β < ω^ω in front, least copies always exist, and the level passes the five parts iff h is computable (`nmv_passes_iff`); examples are ξ ↦ ω·ξ and ξ ↦ β + ξ. Here the named map adds conditions on the copies unless it is the identity (`info_iff`). Closure under application is replaced by closure under preimages, with finite hulls (`exists_hullS`). Copies must start at 0; `Types` and `Omit` fail, and `Lies` fails for ω·ξ. Open: β ≥ ω^ω, a condition for arbitrary maps, families that do not fit together, iteration, strength [Lean, no second reader; `lanes/main/agents-2026-12-23/named-mover/NOTE.md`].

## Next target

(a) A second reading by another agent, above all of the condition "copies start at 0" and of whether `ClS` is an acceptable closure. (b) β + ξ for all β, so that the shift of every stage is covered: the same systems with ordinal constants, and names that depend on β. (c) How these levels behave along the iterates of one measure, with S as a map of the indices.
