# A finite language that passes the test; names for the iterates of order, addition and multiplication

Agent: Claude (Opus 5.6), subagent, 23 December 2026. Modules `RoadCrossRootMainMeasFin{Coll,Pat,Copy,Prog,Need,Ex}.lean` and `RoadCrossRootMainMeasFin{Gap,Mul,Name}.lean` (namespace `MainMeasFin`), `RoadCrossRootMainBenchFin{Def,Const}.lean` (namespace `MainBench`).

**Answer.** Yes. The level `fin` has eight relations with three places, among them order and addition, and passes all five parts of `Level.Passes`, for all regular uncountable θ and all well-orders of the indices (`fin_passes`, `fin_lang`) [Lean]. The number j of x·ω^(ω^j) is no longer part of a relation; the point m = ω^(ω^j) is a place of the pattern. Part 3 of the target (a proof that nothing works) is therefore not needed. Part 4: for order, addition and multiplication the club filter decides all definable relations, and every point of the iterates has a name (`mulDecided`, `times_named`, `times_point`) [Lean]; a level for this structure is not built.

## 1. Wrong, weak or missing, first

- **The patterns of `fin` are a restricted set** (`Good`): decomposed; the first point is 1; products only with places that are given as marks; "consecutive" is decided for 1 and the given marks. This is a condition on the finite set of facts, not on the copies. The last clause cannot be dropped: a pattern without it has copies and no least one, along every nonempty well-order (`open_next`).
- **`Next` names the points ω^(ω^j)**, each by a chain of j + 1 steps from 1. So the names have not disappeared; they are made by one relation instead of infinitely many. It resembles the trick of `trail_passes`, but only these points are named this way. In a least copy of a pattern with n points all marks have j < 2n (`marks_small`).
- **Every point without a seed is a constant of the level** (`fin_const`), as audit 33 found for `decomp`. For these points recovery only says that the relations generate them. The rest of recovery is about the seeds.
- **`Mark`, `Tim`, `Next` are relations on the points of the iterates of (order, addition).** They are not given as relations of the base structure. `Tim x m y` is a partial multiplication: the right factor must be a mark. The product of two seeds is no point of these iterates. `Mark m` is the same as `Tim 1 m m`, so seven relations would do [hand].
- The pointwise minimum of two copies need not be a copy: exponents (ω+1, mark 1) and (ω+5, mark 0) [hand, not in Lean]. So the proof does not go through minima, as `mul_min` did, but through a translation.
- **Multiplication (part 4) stops at the names.** No patterns, no least copies, no level, no recovery for `times`. The relations of `times` are those that respect a game equivalence for some number of moves; they contain what is definable from <, +, ·, and perhaps more.
- `evx_lt_iff` says that the order of two names does not depend on the sample. That it is computed by comparing normal forms twice, one level inside the other, is [hand].
- The examples in `...MeasFinEx` are computations (`#guard`), not kernel proofs.
- No hypothesis needs a large cardinal: θ is any regular uncountable cardinal with the club filter.

## 2. What a map has to keep (part 1)

| Relation | Meaning without names | Theorem | Enough? |
|---|---|---|---|
| "next point after x closed under sums" | for x = ω^e this is x·ω, the map j = 0 only | [hand] | no: bounded j fails, `decompN_not_recover` |
| "next point after x closed under products" | on 1, ω, ω^ω, ω^(ω²), … it is `Next` | `mark_iff`, `next_iff` | no: it fixes all ω^(ω^j), but seeds times ω may move, `tim_needed` |
| `Tim x m y` (x·m = y, m a mark) | product of the values, for almost all samples | `tim_value` | no: j ↦ j + 1 keeps it, `next_needed` |
| `Next` and `Tim` with order, sums, closed, 1, indecomposable | | `fin_recover` | **yes** |

Both counterexamples are maps of an iterate into itself that are no shifts and keep all the other relations, true or false. A relation between the exponents j themselves would bring in the names; it is not used.

**Compared with y = ω^x** (candidate of audit 33). By hand, order, addition and y = ω^x give recovery with fewer relations: j is a sum of ones, then ω^j, then ω^(ω^j), the seeds are the fixed points, and seed·ω^δ = ω^(seed + δ). If a pattern contains with each indecomposable point also its exponent, then every point is a term in the fixed points; the copies are moves of the seeds, and a least copy exists for a simple reason [hand]. Such patterns fix the exponents completely. In `fin` the exponents of indecomposable points are left open and the least copy has to find them, which is where the work is. For patterns with y = ω^x that are not closed in this way least copies are not examined. On these iterates ω^x is also partial: ω^(κ+κ) = κ·κ is no point.

## 3. The level `fin` (part 2)

| Part | Theorem |
|---|---|
| Occ | `fin_occ` |
| Least, Compare, Agree | `fin_uniform` |
| Recover | `fin_recover` |
| all five | **`fin_passes`** |
| finite language | **`fin_lang`**, `finLang` with 8 symbols |
| Common | `fin_common` |
| constants | `fin_const`; for `decomp`: `decomp_const` (proof of audit 33) |

**Proof idea.**
1. `collapse`: finitely many points can be moved down so that ω^D in the exponents becomes a large multiple of ω^(D−1) and higher powers go down by one. Order, sums, closed, 1, indecomposable stay; x·ω^(ω^j) becomes x·ω^(ω^j') for all j ≠ D, true or false. So a minimal copy has no unnecessary gaps between its marks (`red`).
2. Hence the marks of a minimal copy are computed from the pattern (`kv`, `min_places`).
3. `tr` puts these numbers in and gives an old decomposed pattern, primitive recursively (`tr_primrec`). It has the same least copies (`least_tr`), so the first four parts come from `decomp`.
4. Recovery comes from `decomp_recover`: a map that keeps the copies of `fin` keeps those of `decomp` (`carry`); the marks are fixed one after the other by `Next`.

Also new: iterates along well-orders in any universe are well-ordered (`iter_wf`). `prog_right`: the direct program, run on `tr D`, gives the least copy along ω.

**Examples** (`...MeasFinEx`; facts beside order and "first point is 1").

| Pattern | Least copy |
|---|---|
| a mark, next after 1 | 1, ω |
| a mark, not next after 1 | 1, ω^ω |
| three marks, no two consecutive, none next after 1 | 1, ω^ω, ω^(ω³), ω^(ω⁵) |
| `shut true` / `shut false`: a mark m, a seed below an indecomposable point that is not seed·m; m is next after 1, or is not | 1, ω, κ₀, κ₀·ω² / 1, ω^ω, κ₀, κ₀·ω |

The last row shows why `Next` must be decided: the two copies are not comparable.

## 4. Order, addition and multiplication (part 4)

**The relations are decided** (`mulDecided`, `times_mul`). Every ordinal is a finite sum Σ ω^e, and each exponent e is a finite sum Σ ω^f. Order, sums and products depend only on the order of the f's (`Su.op`, `Su.add`, `Su.mul`). So a finite map between the f's that keeps the order keeps all three. The gaps are compared as g = ω^k·p + q: same q, and p = 0 for both or for neither. A move in the game adds a finite set of f's of any size and costs only 1 in k (`Near.block`), if the points are added from below to above. Two ε-numbers beyond a tuple always look the same over it (`Eqv.last`).

**The names** (`uniform`, `times_named`, `times_point`). Let ev s L be the value of a name L for (order, addition).

> The points of the iterates of (θ, <, +, ·) are exactly the finite sums Σ ω^(ev s L), for lists of names L of the iterates of (θ, <, +).

So multiplication adds one more level of powers of ω. The generators are κ_i^(ω^g) and ω^(ω^g) with g < ω^ω (`gen_eq`, `pw_fn`), and the points are the finite sums of finite products of them.

| Point | Name |
|---|---|
| κ_i·κ_j | ω^(κ_i + κ_j) (`seed_mul`) |
| κ_i^ω, the next point after κ_i closed under products | ω^(κ_i·ω) |
| κ_i^κ_i | none; its exponent κ_i·κ_i is no point of (order, addition) [hand] |

The constants are the ordinals below ω^(ω^(ω^ω)) [hand, from the names without seeds]. In the old structure they are those below ω^(ω^ω) (`const_iff`).

| Theorem | Statement |
|---|---|
| `Near.block` | finitely many points at once, loss 1 |
| `Su.op`, `Su.add`, `Su.mul`, `Su.fixed`, `Su.pow_inv` | what finite sums of powers keep |
| `mulDecided`, `times`, `times_choice`, `times_common` | the structure with the club filter as its measure |
| `times_add`, `times_mul`, `tadd_fn`, `tmul_fn`, `pw_fn` | its relations and functions |
| `isolated`, `uniform` | a function has one name for all increasing tuples of ε-numbers |
| `times_named`, `times_point` | every point has a name; every name has a point |
| `evx_lt_iff` | the order of names does not depend on the sample |

## 5. Checks

- Official build through `tools/build.sh`: `scratch/build-summary-1.log`, `scratch/build-summary-2.log`, exit 0, no warning from these files.
- `leanchecker` on all eleven new modules and `RoadCrossRootMainBench`: exit 0 (`scratch/kernel1.log`, `scratch/kernel2.log`).
- Axioms (`scratch/AxFin.lean`): 347 declarations, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
- Nothing from the blocked list; no safeguard stop.

## 6. Suggested changes to ROADMAP.md

1. Stage 3 row, after `decomp`: "**With finitely many relations** (`fin_passes`, `fin_lang`): order, sums, closed, 1, indecomposable, x·m = y for a mark m, and consecutive marks among ω, ω^ω, ω^(ω²), … Patterns are decomposed, with 'consecutive' decided for the given marks. Neither the products nor 'consecutive' can be left out (`tim_needed`, `next_needed`). Points without a seed are constants of the level (`fin_const`)."
2. "Recovery with finitely many relations" can leave the list of what is missing. In its place: "a level for order, addition and multiplication".
3. New line: "Order, addition and multiplication: the club filter decides the definable relations, for every regular uncountable θ; the points of the iterates are the finite sums of ω^p, p a point for order and addition (`mulDecided`, `times_named`, `times_point`). No patterns yet."
4. Row for the table in `RoadCrossRootMainBench.lean` (not added): `fin` | `fin_occ` | `fin_uniform` | `fin_uniform` | `fin_uniform` | `fin_recover` | `Passes.front`.

## 7. Next target

A level for `times`: patterns with <, x + y = z, x·y = z, decomposed for sums and products. First question: with full multiplication, are the marks and `Next` still needed for recovery? An increasing map of the exponents g of the generators, such as j ↦ j + 1 at g = ω^j, keeps order, sums and products [hand], so some relation such as "next point closed under products" will be needed. Second question: does `collapse` act on the generators κ^(ω^g)? Their exponents g have the same form as the exponents of the old structure.
