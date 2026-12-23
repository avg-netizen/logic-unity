# Label-level: the finite language with all patterns

23 December 2026, Claude lane (Opus 5.6). Grades: [Lean] is in a library module, [hand] is argued here only, [open] is not known to me. No existing module and not ROADMAP.md is changed. Not audited.

## 1. Result

The level `lab` has the points, worlds, relations and embeddings of `fin`: the iterates of (order, addition) on any regular uncountable θ along all well-orders, with x < y, x + y = z, "closed", x = 1, "indecomposable", x·m = y for a mark m, "m is a mark", "consecutive marks". Its patterns are all finite sets of signed facts. One theorem, `lab_all` [Lean]:

| Part | `lab` | Where |
|---|---|---|
| B (`Types`), F (`Few`) | yes, all worlds | `lab_types`, `lab_lang`, `lab_few` |
| Second score (`Front`), so occurrence | yes, every world, also finite index orders | `lab_front`, `lab_occ` |
| Agreement | for minimal copies (`Level.AgreeMin`, new): any two worlds with infinite index orders, also with different θ | `lab_agree` |
| Recovery, common worlds | yes | `lab_recover`, `lab_common` |
| Least copies | **no, in no world** | `lab_not_least`, `typ_no_least` |

**The decomposed patterns are a tool, not a restriction of the result** (`names_forgotten`) [Lean]: a program computes from a pattern D alone a finite list of decomposed patterns, and in every world the minimal copies of D are exactly the restrictions of the least copies of the patterns on this list.

## 2. Weak points

1. **`lab` does not pass `Level.Passes`.** `Least` fails [Lean], and with it `Compare`, `Agree` and `Uniform` [hand, they ask for least copies]. It has B and F with the second score, occurrence and recovery. Whether this counts as a finished level under decision 7 is not for me to say.
2. The failure is not due to patterns that say too little: the pattern of all facts about (2,3,7) has the copy (3,4,5) and no least copy (`typ_no_least`) [Lean]. With B this cannot be repaired by the choice of patterns.
3. **`AgreeMin` is my definition.** The minimal copies in the two worlds correspond, for all patterns at once, with the same comparison of all points. Together with least copies in both worlds it gives `Agree` (`AgreeMin.agree`) [Lean]. It is proved for two infinite index orders and for isomorphic ones (`lab_agree_iso`). Between a finite index order with k elements and a longer one it fails: k + 1 closed points above 1 occur only in the longer one [hand].
4. **Every point without a seed is still a constant** (`lab_const`), and all maps that keep copies fix these points (`lab_fixes`) [Lean]. The relation "consecutive marks" names ω^(ω^j) by a chain of j + 1 steps. B and F exclude patterns made to fit, not constants. So recovery says something about the iteration only through the seeds: the maps are the increasing maps of the index orders.
5. **Not all copies come from finitely many decomposed patterns**, in any world (`not_exhausted`) [Lean]. For the pattern with one point and no fact, each place of a decomposed pattern has at most one natural number as a value (`built_nt`). So the first half of the proposed target NAMES FORGOTTEN is false as stated; the second half, for minimal copies, is `names_forgotten`.
6. No large cardinal, no strength, no moving maps. The worlds exist for every regular uncountable θ. The level says nothing about row 21 of the blocked list.
7. The programs are primitive recursive but only of use in proofs: the search space is far too large to run.
8. Recovery and `Common` are taken from `fin` and `decomp`; an error there would be an error here.
9. B is about nonempty finite sets of points, given in increasing order.

## 3. The answers to the four questions

**B and F.** For all worlds, that is all regular uncountable θ and all well-orders. B: the pattern `typ x` of all facts about a tuple x. F: from the finite language, `OfLang.few`. In `fin` the codes from 7 on all mean "consecutive", which `low7` takes care of.

**Recovery.** From `fin_recover`, since the patterns of `fin` are among those of `lab`; the other direction because renaming seeds by an increasing map keeps all facts, true or false (`shf_yh`).

**Occurrence and minimal copies.** The proof does not go through `closings_spec`.

1. In a minimal copy of a pattern with n points the marks are among ω^(ω^j) with j < 2n (`small`). Otherwise two neighbouring places of 1, ω, ω^ω, … are free, and moving the points above them down keeps all facts (`press_yh`).
2. So a minimal copy, with the point 1 added, is a minimal copy of one of finitely many patterns `T D K` in the language with the maps x ↦ x·ω^(ω^j), where K says which points are 1 or marks, and which ones (`lift_min`). For these patterns a finite search space is known (`cop_cnd`).
3. This gives the exact list `minY D` along ω (`minY_iff`), by a primitive recursive function (`minY_primrec`). The list does not depend on θ.
4. Along an infinite well-order every tuple lies above the image of a tuple along ω with the same facts (`low_inf`). So the minimal copies are the list `minY D` with the first elements of the order for the seeds (`min_names`): **the same names in all these worlds**.
5. Along an order with k elements they are the names on the list that use only the seeds below k (`min_fin`).

"Consecutive" need not be decided in the pattern: open questions only make the list longer.

**What the level does not show** is `lab_limits` [Lean]: least copies fail even for patterns that decide everything; points without seeds are constants; the maps that keep copies fix them; finitely many decomposed patterns do not give all copies.

## 4. NAMES FORGOTTEN, for one measure without moving maps

For each pattern D let `rfn D` be the patterns of all allowed facts about 1, the names v and what they are made of, for v in `minY D`. Then [Lean]:

- each pattern on the list is one of `fin` (`Good`), and D sits on its points 1, …, n;
- `rfn` is primitive recursive (`rfn_primrec`) and does not depend on the world;
- in every world, every copy of a pattern on the list restricts to a copy of D;
- in every world, the minimal copies of D are exactly the restrictions of the least copies of the patterns on the list. It is not necessary to take the minimal ones among the restrictions.

What is false is that the restrictions of all copies exhaust the copies of D (weak point 5). True instead: every copy of D lies above such a restriction, because it lies above a minimal copy. Each single copy of D is the restriction of a copy of some decomposed pattern, but the number of patterns needed is infinite [hand, from `dia_all`].

The step that makes this work is `dia_all`: a decomposed pattern with all allowed facts decides all facts about its points, also those that patterns of `fin` may not contain.

A weakness of the statement: the list is computed from the minimal copies, so it is not an independent way to find them. An independent one is `minY`, or `closings` for `decomp`.

## 5. Wording for test-content

- B is about nonempty finite sets of points (`0 < n` in `Level.Types`).
- `filled_passes` survives B exactly for a relation that is fixed by order and equality alone (`filled_types` asks that R is the same for all pairs x < y). The table in `test-content/NOTE.md` says this; "B excludes the filled patterns" in its section 6, item 10, should be read with this exception.

## 6. Modules

- `RoadCrossRootMainMeasLabMin`: `press`, `press_yh`, `small`, `T`, `lift_min`.
- `RoadCrossRootMainMeasLabProg`: `tstY_iff`, `cndY_spec`, `minY`, `minY_iff`, `minY_primrec`.
- `RoadCrossRootMainMeasLabWorld`: `shf`, `low_inf`, `min_inf`, `min_names`, `min_fin`.
- `RoadCrossRootMainBenchLabDef`: `Level.AgreeMin`, `lab` and its parts, `typ_no_least`, `mul_pat`, `lab_const`, `lab_all`.
- `RoadCrossRootMainBenchLabName`: `dia_all`, `rfn`, `names_forgotten`, `not_exhausted`, `lab_limits`.

Official builds with exit 0: `scratch/build-summary-1.log` to `-5.log`; the last one has all five modules. `scratch/Ax.lean`, `Ax.log`: 291 declarations, no `sorry`, at most `propext`, `Classical.choice`, `Quot.sound`; no clash of names when imported together with the `RoadCrossRootMainBench*` modules listed there.

## 7. Open

- A form of the first score that fits levels with B, where least copies fail. `Front` with `AgreeMin` is one candidate.
- Whether `sums` (order and addition only) has the second score in all worlds. `low_inf` has all it needs for infinite well-orders [hand]; recovery fails there in any case.

## 8. Proposed text for ROADMAP.md

> **All patterns, one measure** (`lab`, `RoadCrossRootMainBenchLabDef`, `BenchLabName`) [Lean, not audited]. The finite language of `fin` with all finite sets of signed facts as patterns, for all regular uncountable θ and all well-orders. It meets `Types` and `Few`, with recovery, common worlds, decidable occurrence and the second score in every world; the minimal copies have the same names in all worlds with infinite index orders (`lab_all`). It does not pass `Level.Passes`: least copies fail in every world, also for patterns that decide all facts about their points (`typ_no_least`). A program finds for every pattern finitely many decomposed patterns whose least copies restrict exactly to its minimal copies, in every world (`names_forgotten`); no finite list gives all copies (`not_exhausted`). Points without seeds remain constants (`lab_const`). No moving maps, no strength. Note: `lanes/main/agents-2026-12-23/label-level/NOTE.md`.

For the candidate target NAMES FORGOTTEN: for one measure without moving maps it is done in the form "minimal copies = restrictions of least copies"; the form "finitely many refinements exhaust all copies" is false.
