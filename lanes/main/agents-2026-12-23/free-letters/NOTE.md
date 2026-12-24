# Free letters: patterns whose copies are not only renamings of seeds

23 December 2026, Claude lane (Opus 5.6). Grades: [Lean] is in a library module, [computation] was run, [hand] is argued here only, [open] is not known to me. Not audited. No existing module is changed, except one row (`pcl`) in the table of `RoadCrossRootMainBench.lean`, as allowed. The closure was committed as text (`CLOSURE.md`, commit ca843dc) after the lemma on ordinals `greedy` and before patterns, level and the theorem on maps; it was not changed afterwards.

A letter is ω^(ω^f). The marks are the letters with f < ω, and x^m = y says f(y) = f(x) + ω^(f(m)).

## 1. Wrong, weak or missing

1. **The patterns do not see the measure.** The least copies contain no seeds (`frl_seedless`), and every pattern occurs in every world, also in the world without seeds (`frl_occurs`) [Lean]. The place of κ in {0, 1, ω, κ, κ^ω} also takes the values ω^(ω^2), ω^(ω^3), … (`frl_seed_copy`). Only the part "recover" knows that there are seeds. In this sense the level says less than `pcl`, although its copies are richer.
2. **Recovery is partly by definition.** The embeddings of `frl` are the class `Move`, which was found from the patterns. With the renamings of seeds as embeddings the part fails (`frl_shift_fails`) [Lean]. What is left as a theorem is in section 3. A map such as κ ↦ κ^ω is not known to me to be a natural map of iterates; I make no claim that it comes from an embedding of models.
3. **Least copies need a sign for ω.** Without it they fail (`fro_not_least`) [Lean]. In `frl` the relation "x = ω" replaces "closed letter", and ω belongs to every closed set. This was a choice made in order to have least copies. All maps in question fix ω anyway, so the choice does not change the class of maps (`fro_recover`).
4. **The closure had to change.** With the closure `Cl` of `closed-products` the copies of a closed set are not all closed: {0, 1, ω, κ^ω} is a copy of {0, 1, ω, κ} (`not_closed_copy`) [Lean]. The new closure `Cf` has no rule for powers. So a closed set may contain κ^ω and not κ, and the pattern then does not say that this letter is a power.
5. The class of patterns is again given by a program that reads names (`CPf`); a list of axioms on the facts alone is [open]. 0, 1, ω are required, so `Types` and `Omit` fail for all finite sets. x^m = y is defined on names, as in `product-level`.
6. An example in my working notes was wrong: {0, 1, ω, κ, κ', κ'^ω} does have a least copy without a sign for ω, with the exponents (0, 2, 4, 5). An example with a power is {0, 1, ω, κ, κ', κ'', κ''^ω}: exponents (0, 2, 4, 6, 7) and (1, 2, 3, ω+1, ω·2), and nothing below both [hand].
7. No strength, no use in a proof, no moving maps, no functions F.

## 2. The copies (question 1)

`cop_charF` [Lean]: the copies of a pattern are exactly the choices of letters t at the letter places of D that are increasing, have ω at the place of ω, and satisfy x^m = y exactly where D says so (`LF`). All other points are fixed words in these letters.

**Yes, there are patterns with a power whose copies are not images of one copy**, neither under renamings nor under the larger class of embeddings: `frl_not_rigid` [Lean], for the pattern of {0, 1, ω, κ, κ^ω}, for all copies in all worlds. Reason: the place of κ takes the values ω^(ω^2) and ω^(ω^3), and all embeddings fix points without seeds.

## 3. The maps (main question)

For h: X → Y strictly increasing and **any** u: X → finite lists of numbers (exponents below ω^ω) let `kp h u` send the letter (seed i, exponent l) to (seed h(i), exponent u(i) + l) and fix letters without seeds. On points: κ_i ↦ κ_(h i)^(ω^(u i)), the rest follows by sums and products. `Move` is the class of maps N(X) → N(Y) given in this way. Renamings are the maps with u = 0 (`shift_move`).

| Statement [Lean] | Name |
|---|---|
| Every pair (h, u) gives a map, and it keeps all seven relations, true and false | `move_exists`, `move_relf` |
| **A map keeps the true facts x + y = z, x·y = z, x^m = y if and only if it is in `Move`** | `move_iff` |
| h and the values of u are determined by the map | `move_unique` |
| The maps that carry copies of finite `Cl`-closed sets to copies, with the relations of `pcl` except "closed letter", are exactly `Move` | `cl_moves_iff` |
| The same for the patterns of `frl` and of `fro` | `frl_recover`, `fro_recover` |
| κ ↦ κ^ω is one of them and is no renaming | `move_not_shift`, `frl_emb_more` |

**What is by definition and what is a theorem.** By definition: these maps are called embeddings. Theorem: carrying copies, keeping the true facts of three relations, and being given by (h, u) are the same; order, ω, the indecomposable points, the false facts and injectivity are not assumed but follow; all pairs (h, u) occur. So exactly one thing was lost with "closed letter", the exponent u(i) for each seed.

**Idea of the proof.** Let G be the map on letters. From ω^ω = ω^(ω^1) and because ω and ω^ω are used as marks, G(ω) = ω^(ω^j) and G(ω^ω) = ω^(ω^k) with j, k < ω, and k = j + ω^j; so j = 0 and ω is fixed. By induction all marks are fixed, and in terms of exponents G(f + ω^j) = G(f) + ω^j. Letters without seeds are therefore fixed. A seed is above all letters without seeds, so its image has a seed. Two seeds i < i' cannot go to letters with the same seed, because (i, u(i')) lies below i' and would have to go below (h(i'), u(i')).

## 4. Least copies (question 3)

- **Without a sign for ω: no.** The smallest example is {0, 1, ω, κ, κ'} (`no_least`, `fro_not_least`) [Lean], in every world with two seeds: the exponents (0, 2, 4) and (1, 2, 3) give copies, and a copy below both would have (0, 2, 3), but 3 = 2 + 1 is a power. Closed sets with at most four points have least copies [hand].
- **The second score holds** (`fro_front`) [Lean]: in every world each copy is above a minimal one, there are finitely many minimal copies for each pattern, and names of them are computed. Proof: a copy with ω added is a closed set for `Cf`, so it is a part of a copy of a pattern of `frl` with at most one more point (`fro_refines`, `refs_primrec`); then `Refines.front_passes`.
- **With the sign for ω: yes, for every closed set** (`names_least`) [Lean]. The exponents are chosen from left to right (`greedy`): the value is forced if the letter is a power of earlier letters, else it is the successor of the largest lower bound that comes from the earlier letters. All values are below ω^ω.

## 5. The level (question 4)

The answers are good enough for a level, with the reservations 1 to 3 of section 1. For every regular uncountable θ and every well-order; no large cardinal.

| Part | `frl` (sign for ω) | `fro` (no sign for ω) |
|---|---|---|
| Copies = finite closed sets, one pattern each, same pattern iff isomorphic, also between worlds | `frl_rep` | all `Cl` and `Cf` sets are copies, and the pattern determines the six relations: `raw_all`; copies with ω added are closed: `raw_closed` |
| Five parts of `Passes` | yes, `frl_passes` | **no**, `fro_not_passes` |
| Occ | every pattern in every world, `frl_occurs` | follows from `fro_front` (`Front.occ`) |
| Least, Compare, Agree | `frl_least`, `frl_test`, one primitive recursive test | **no**, `fro_not_least` |
| Recover (class `Move`) | `frl_recover` | `fro_recover` |
| Second score | `Passes.front` | `fro_front` |
| Common worlds, finite language, F, W | `frl_common`, `frl_lang`, `frl_few`, `frl_lies` | not done |
| B for closed sets; B and C for all finite sets | yes, `frl_types`; **no**, `frl_not_types`, `frl_not_omit` | not done |
| Constants = points without seeds | `frl_const_iff` | not done |
| Pattern of the least closed set, primitive recursive in names | `patF_primrec`, `patF_cp`, `frl_all` | |

## 6. `clos` without "closed" (question 5) [hand]

The same happens, with one more freedom: 1 is fixed, but nothing fixes the first mark, so the maps that carry copies are given by (c, h, u) with c a number that is added to the numbers of all marks, h strictly increasing, u arbitrary: (none, l) ↦ (none, l + c), (i, l) ↦ (h i, u(i) followed by l + c).
So recovery of the renamings fails there too, already for c = 0; I have not looked at least copies, and nothing of this is in Lean.

## 7. Modules and checks

`RoadCrossRootMainMeasFrl` + `Greedy` (choice of exponents), `Rel` (relations, transfer), `Def` (closure, hull), `Pat` (patterns, reading, least copy), `Rep` (representation), `Maps` (the maps), `Least` (no least copy, copies that are not closed), `Prog` (programs); `RoadCrossRootMainBenchFrl` + `Def` (level `frl`), `Sub` (constants, copies that are not images), `Raw` (level `fro`, second score).

- Official builds, exit 0: `scratch/build-summary-1.log`, `-2.log`; together all eleven modules in their final form and `RoadCrossRootMainBench`.
- Axioms (`scratch/AxFrl.lean`, `.log`): 393 declarations, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
- leanchecker: exit 0 on all eleven modules and on `RoadCrossRootMainBench` (`scratch/kernel1.log`, `kernel2.log`).
- Hypotheses: `no_least` and `fro_not_least` need two seeds, `not_closed_copy`, `move_not_shift`, `frl_emb_more`, `frl_shift_fails` one seed; such worlds exist for every θ. `frl_not_rigid` has none.
- Examples [computation, `scratch/ExFrl.lean`], exponents f of the letters in the least copy: {ω, κ}: 0, 2. {ω, κ, κ^ω}: 0, 2, 3. The least closed set around κ^(ω^ω·ω) is {0, 1, ω, κ^(ω^ω·ω)}, with the pattern of {0, 1, ω, κ}. {ω, κ, κ'}: 0, 2, 4. {ω, κ, κ', κ'^ω}: 0, 2, 4, 5. {ω, ω^ω, κ, κ^(ω^ω)}: 0, 1, ω+1, ω·2.

## 8. Proposed text for ROADMAP.md

> **Closed sets with products, without "closed letter"** (`frl`, `fro`, `RoadCrossRootMainBenchFrlDef`, `...Sub`, `...Raw`) [Lean, not audited]. **The maps that carry copies to copies are exactly κ_i ↦ κ_(h i)^(ω^(u i)) with h strictly increasing and u arbitrary**; the same maps are the ones that keep the true facts of x + y = z, x·y = z and x^m = y (`move_iff`). So "closed letter" is what makes the embeddings renamings. The level `frl` has "x = ω" in place of "closed letter" and a closure without a rule for powers; it passes `Level.Passes` with this class as embeddings, so recovery is partly by definition; with renamings it fails (`frl_shift_fails`). The copies are the finite closed sets (`frl_rep`) and are not all images of one copy (`frl_not_rigid`). Weak: **the least copies contain no seeds and every pattern occurs in every world, so the patterns do not see the measure** (`frl_seedless`, `frl_occurs`). Without a sign for ω least copies fail, first at {0, 1, ω, κ, κ'} (`fro_not_least`), and the second score holds (`fro_front`). Note: `lanes/main/agents-2026-12-23/free-letters/NOTE.md`.

Rows for the table in `RoadCrossRootMainBench.lean` (not added): `frl` in `RoadCrossRootMainBenchFrlDef`, all parts, with the remark "every pattern occurs without seeds"; `fro` in `RoadCrossRootMainBenchFrlRaw`: Occ by `Front.occ`, Least fails `fro_not_least`, Recover `fro_recover`, Front `fro_front`.

## 9. Next target

`pcl` and `frl` are two ends: with "closed letter" the copies are renamings, without it the patterns do not see the seeds. A relation between the two would be "x and y have the same seed" or "x has a seed" (y is above all letters without seeds): then seeds cannot be exchanged for ω^(ω^2), but κ and κ^ω may still be. Question: which maps remain (I expect the same class `Move`, since these maps keep both relations [hand]), do least copies survive, and does occurrence then count seeds. If it works, the level sees the measure and its copies are not all renamings.
