# The benchmark test as one statement

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-benchmark-test`. Modules `RoadCrossRootMainBench{Def,Order,Zero,Move,Mixed,Guard}` and `RoadCrossRootMainBench` (imports all; `benchmark`). Namespace `LogicUnity.CrossRepo.MainBench`. All grades [Lean] unless another is given. The instances use results that existed; no open part was worked on.

## What is weak

1. **A calculus with one point passes** (`point_passes`), and one without worlds passes for no reason. The five parts do not measure strength or use; these stay in words. For the two levels that pass here, a world where every pattern occurs exists (`zero_full`, `order_full`).
2. **Recovery depends on the embeddings that are given.** With "the maps that carry copies to copies" as embeddings, `Recover` is true by definition. For stage 0 it is close to that: the embeddings are the increasing maps that keep and reflect ≤₁ and ≤₂, and the patterns with two points already say this. For the order calculus it is a theorem: the embeddings are the shifts of the indices.
3. **The order calculus passes for the points with a name only.** These are the points without parameters (`named_iff_free`). Constants from ω^ω on are not points of this level.
4. **`Occ` says that a test exists for each world, not that one is found uniformly.** In stage 0 it depends on the height of the core of the hierarchy, in the order calculus on whether the index order is finite, and on its size.
5. **`Compare` and `Agree` are not independent of `Least`**: a name is a pointed pattern with its value in the least copy, so both fail where least copies fail. For one mover, "fails" in these two columns says nothing beyond `one_mover`.
6. **Mixed is compared by ranks, not by least charts.** `mixed_compare` and `mixed_agree` are the same kind of statement as `Compare` and `Agree`, for another value of a name. They are not cells of the test in the reading for stage 0.
7. **`oneMover_not_recover` is relative to a choice**: the embeddings are the increasing maps of the indices, as without movers. Which embeddings patterns with movers should recover is not settled.
8. **Constants as patterns pass** (audit 26). So "passes" says something only together with the copies of the level, which have to be judged separately. In particular, Mixed with the rank of a tape as its one point passes because `MixedOcc` holds (`mixed_tag` with `mixedOcc`); this is not the level `charts` meant here, where `MixedLeast` is open. More in `mixed-occ/NOTE.md`.
9. `Common` (below) is trivial for index orders: they are put one after the other.

## The statement (`RoadCrossRootMainBenchDef`)

`Level`: codes of patterns (`Primcodable`) with a computable number of points; worlds; a linearly ordered set of points for each world; the copies of a pattern; the embeddings between worlds.

| Part | Definition | In words |
|---|---|---|
| 1 | `Occ w` | the set of patterns that have a copy in w is a `ComputablePred` |
| 2 | `Least w` | every pattern with a copy in w has a copy pointwise below all others; it is unique (`least_unique`) |
| 3 | `Compare w` | a computable test decides, for pointed patterns (p,i), (q,j) that occur, whether the i-th point of the least copy of p is ≤ the j-th point of that of q |
| 4 | `Agree w w'` | for p, q that occur in both worlds, these comparisons have the same answers in w and w' |
| 5 | `Recover w w'` | a map of the points carries copies to copies iff it is one of the embeddings |
| | `Passes` | all five, for all worlds |
| score 2 | `Front w` | a computable function lists, for each pattern, exactly the minimal copies, by names whose order is computable, and every copy is above a minimal one |

Relations: `Agree w w ↔ Least w` (`agree_self`); one test for all worlds gives 2, 3 and 4 (`passes_of`); 1 and 3 give score 2 (`Front.of_least`, `Passes.front`), not conversely (`fork_guard`); score 2 gives 1 (`Front.occ`); `Compare` is `Least` with a computable comparison of names in the general sense `CompareBy` (`compare_iff`).

### Readings that were chosen, and why

- **Names are pointed patterns.** This is Carlson's reading. It does not prevent that a computable presentation of an order passes: with constants as patterns (one point, one copy, its value) every one does (audit 26, `tag_passes`, `rat_passes`). An earlier version of this note said that pointed patterns prevent this; that was wrong. `Passes` does not check which copies a level uses.
- **`Compare` and `Agree` say that least copies exist.** The conditional form ("for all least copies …") holds for a level with no least copies. The conjunction `Passes` is the same in both forms.
- **Agreement is about shared patterns only**, as in the text of ROADMAP. That two worlds have different patterns is allowed. With movers they do (`not_along_nat`).
- **`Front` asks for names with a computable order.** Otherwise the names can hide what is not computable (`hidden_guard`).
- **A copy in stage 0 is exact** (it reflects the relations). Carlson minimizes over coverings, which only keep them; the least one is the same (`low_exact`, `low_least`).
- **Embeddings are part of the data**, so that recovery is a statement about them.

### Comparison under iteration

`Common`: any two worlds embed in one world. It is a proposal and not part of `Passes`. It is not empty (`apart` passes all five parts and fails it) and not made for one example (`order_common`, `movers_common`), but in both it only puts index orders together. Comparison by iteration in the usual sense asks that the embeddings are iterations and that one of the two ends in an initial part of the other; the levels here have no data for this. So the condition stays in words.

Strength from both sides and use in a proof stay in words as well.

## Level × part

F: Laver's F is total (`Leveled`). Without F: no hypothesis. "Open" is always relative to the library.

| Level | 1 `Occ` | 2 `Least` | 3 `Compare` | 4 `Agree` | 5 `Recover` | Score 2 `Front` | `Common` |
|---|---|---|---|---|---|---|---|
| **Stage 0** (`zero`): all sound order-two hierarchies on well-orders | `zero_occ` | from `zero_uniform` | `zero_uniform` | `zero_uniform` | `zero_recover` (close to the definition) | `zero_passes.front` | not examined |
| **Order calculus of one measure** (`order`): θ regular, uncountable, any well-order of indices, points with a name | `order_occ` | from `order_uniform` | `order_uniform` | `order_uniform`, also for different θ | `order_recover` | `order_passes.front` | `order_common` |
| **One mover** (`oneMover`), index orders α ≥ ω | α = ω^r (r ≥ 1): `movers_occ_pow`; α ≥ ω^ω: `movers_occ_high`; other α: open | **fails** for every α: `oneMover_not_least` | **fails**: `oneMover_not_compare` | **fails**: `oneMover_not_agree` | **fails** along ω for the increasing maps: `oneMover_not_recover`; other α, other embeddings: open | α = ω: `movers_front`; other α: the list is finite (`minimal_finite`), a program is open | `movers_common` |
| **All valid tapes**, charts in ℕ (`charts Valid`, stage 2c) | F: `charts_occ` with `valid_computable` | **fails** under F: `valid_not_least` | **fails** under F: `valid_not_compare` | **fails** under F: `valid_not_compare` | open (RECOVER) | F: the finite list is exact, `charts_front`; that it is `Computable`: open | one world |
| **Mixed**, base ε (stage 2b) | (O1) | (O2); the stem: `stem_least_copy` | least charts: (O3); ranks: `mixed_compare` | least charts: (O3); ranks, for any two families of base steps: `mixed_agree` | (O4) | as for all valid tapes | one world |

Not in the table: order and addition (`all_named`, `cmp_primrec`, `recover_plus`), higher rows, E and I. Not examined here.

### Open parts of Mixed, stated and not worked on

- (O1) `MixedOcc`: the language with base ε is a `ComputablePred`. A program that is right exists (`tape_recognized`), and so does a computable test for the larger class (`treeBase_computable`); what is missing is that the program is `Computable` in the sense of mathlib. With it, `charts_occ` fills the cell under F.
- (O2) `MixedLeast`: under F, every valid tape of the language with base ε has a pointwise least chart (`mixedLeast_iff`). MIXED-MINIMA.
- (O3) `(charts (InLanguage epsStep) E).Compare ()` and `.Agree () ()`. Each of the two implies (O2) (`Level.Compare.least`, `Level.agree_self`).
- (O4) Which maps carry patterns on arbitrary points, across unrelated movers. No set E of embeddings has been proposed for which `Recover` could be asked. RECOVER. On critical names the patterns recover only the table (`RoadRecoverPattern.named_invariant`).
- Comparison under iteration, strength bounds from both sides, use in a proof: in words, open.

## The test is not too weak: calculi that fail (`RoadCrossRootMainBenchGuard`)

| Calculus | Fails | Passes | Idea |
|---|---|---|---|
| `halting` | 1 | 2–5 | a pattern occurs iff a program halts |
| `fork` | 2 (so 3, 4) | 1, 5, score 2 | two copies (0,2), (1,1) |
| `hidden` | 3, score 2 | 1, 2, 4, 5 | the least copy is the point 0 or 1, by halting |
| `swap` | 4 | 1, 2, 3, 5 | two worlds in opposite order |
| `bare` | 5 | 1–4 | patterns record only the order, the embeddings are n ↦ n + k |
| `spread` | score 2 | 1 | infinitely many minimal copies |
| `apart` | `Common` | 1–5 | two worlds without a map between them |

Theorems: `halting_guard`, …, `apart_guard`.

## Proposed text for ROADMAP.md (not edited here)

"Where this is going", after "… and a use in an actual proof.":

> **The part that can be stated is one definition [Lean, `RoadCrossRootMainBench`]:** `Level.Passes` asks, for an arbitrary calculus of finite patterns, that occurrence is decidable, least copies exist, names (pointed patterns) have a computable comparison, any two worlds agree on shared patterns, and the maps that carry copies to copies are the given embeddings. `Level.Front` is the second score. Stage 0 passes (`zero_passes`), and so does the order calculus of one measure, for the points with a name (`order_passes`). Patterns with one moving map do not pass along any infinite index order (`oneMover_not_passes`); along ω they have the second score (`movers_front`). For each part a calculus fails it. Comparison under iteration, strength and use are not in the definition, and a calculus with one point passes it. Table level × part: `lanes/main/agents-2026-12-23/benchmark-test/NOTE.md`.

The last sentence of that paragraph, instead of "No moving level passes this test yet.":

> **No level whose patterns contain moving maps passes this test yet.** The order calculus of stage 3 passes the part that is stated in Lean; its patterns contain points only, and strength bounds from both sides are missing.

Row 2b, "Lacks": "a proof that recognition is `Computable` (`MixedOcc`)". The comparison of ranks is computable (`mixed_compare`).

## Build and audit

Official build of `RoadCrossRootMainBench`: 6898 jobs, EXIT 0 (`scratch/build-summary.log`). `scratch/AxBench.lean`: 39 theorems, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. No existing module was changed. The files `scratch/Bench*.lean` are the modules with short import names. The definitions were not read by anyone else, and Carlson's papers were not opened: "Carlson's reading" of names is taken from the library (`RnCarlson313`, `RnCategoricity`).
