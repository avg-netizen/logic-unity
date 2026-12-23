# Recognition of Mixed, lists of minimal charts, order and addition as a level

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-mixed-occ`. Modules `RoadCrossRootMainBench{Occ,OccTab,OccFront,Sum,SumLang}`, namespace `LogicUnity.CrossRepo.MainBench`. Grade [Lean] unless another is given. This continues `benchmark-test/NOTE.md`.

F: Laver's F is total (`Leveled`).

## What is weak

1. **Mixed does not pass the test, and nothing here brings least charts nearer.** `MixedLeast` is open (blocked list, 11), and with it comparison and agreement of names, and recovery (12). The new cells are occurrence and the second score, both under F.
2. **"Mixed passes" can be made true by a trick and must not be quoted.** With the rank of a tape as its one point and one copy, all five parts hold as soon as `MixedOcc` is proved (audit 26, `mixed_tag`). It is proved now. This is not the level `charts`.
3. **`mixedOcc` is short.** The parser `decode` was already proved `Computable` in `RoadCrossRootMainCompSyn`, and `decode_spec` was there too; the theorem puts them together.
4. **The lists for valid tapes need F.** The program for the bound searches until it finds a chart; only F says that it ends. No running time is given, and the program is not one to run.
5. **Recovery for order and addition fails** (settled later, `sums_not_recover`). See below.
6. **The condition "finite language" does not repair `Passes`.** It excludes plain constants, but also the order calculus of one measure, and it lets the same trick through in another form.

## 1. Mixed: occurrence

- `mixedOcc : MixedOcc`: the language with base ε is a `ComputablePred`. No hypothesis. `inLanguage_computable`: the same for every base with the shift property (`Product.Segment`).
- `mixed_occ`: under F, occurrence among the dyadic charts is decidable, and every tape of the language occurs. `mixed_proper`: the language is neither empty nor everything.

Only recognition: no translation of tapes into chain names was used or attempted.

## 2. All valid tapes: the second score

- `value_computable`: the Laver tables, uniformly in the size. `admitted_computable`: "xs is an admitted chart of P" is a `ComputablePred`. Both without hypothesis.
- `front_computable`: under F, `front H` is `Computable`. This is the function of `RealizeTapeFront`, not another one.
- `charts_front_level`: under F, `(charts K E).Front ()` for every decidable K. `valid_front`: all valid tapes have occurrence and the second score, and fail the first. `mixed_front`: Mixed has the second score.

## 3. Order and addition of one measure (`sums r h`)

Patterns: finitely many points with signed facts x a < x b, x a + x b = x c, "closed", x a = 1. Worlds: all linear orders in `Type`. Points: those of the iterate. Embeddings: the shifts, from increasing maps of the indices.

- First score fails along every index order: `sums_not_least` (two positive facts), `sums_not_least_neg` (a pattern that decides every fact about its three points). So `sums_not_compare`, `sums_not_agree`, `sums_not_passes`.
- `sums_occ`: occurrence is decidable along every index order, finite ones included; `sums_occurs_eq`: all infinite ones have the same patterns.
- `sums_front`: second score along ω. Along other orders: open.
- `sums_carries`: shifts carry copies to copies. `sums_common`: two index orders embed in one (they are put one after the other).
- **`Recover` fails** (`sums_not_recover` in `BenchSumRec`, added with the target `level-example`), between any two index orders with an increasing map from the first to the second: the map `raise` keeps and reflects order, sums, 1 and closed points (`raiseP_facts`) and is not a shift (`raiseP_moves`). `recover_plus` characterizes the shifts among the maps that keep the maps x ↦ x·ω^(ω^j) as well; these are not facts of these patterns.

## 4. A condition against constants (question from audit 26)

`Level.OfLang S`: every world interprets a finite relational language S, and a copy of p is a tuple with the signed facts of p. The old definitions are unchanged.

| Level | `OfLang` for a finite language |
|---|---|
| Stage 0 | yes, with exact copies: `zero_lang` |
| Order and addition | yes, with signed facts: `sums_lang` |
| Constants as patterns, infinitely many values | **no**: `consts_not_lang` |
| Order calculus of one measure | **no**, in every world: `order_not_lang` |
| `trail`: points x 0, x 1, … with "is x 0" and "is the next" | yes: `trail_lang`, and it **passes** for every computable order: `trail_passes` |
| One mover; charts of tapes | not examined |

The reason in both negative rows is `few_copies`: in a finite language the patterns with n points have only finitely many sets of copies in a world. The order calculus has infinitely many one-point patterns without a seed, the names ω^m, each with one copy. These are constants themselves, so a condition on patterns with n points that excludes constants excludes this level.

`trail` shows that the condition is not enough even where it holds: a finite language can carry the numbering of the points, and then finite patterns name them one after the other. `trail_dual`: this passes on an order that is not a well-order.

So the answer to the question is no for this condition: **stage 0 meets it, the order calculus does not, and it does not stop the trick.** With hidden points in patterns the order calculus might be brought into a finite language, but the names ω^m would then be reached by such a chain [hand, not worked out]. What separates stage 0 from `trail` is that its relations are not free: they are defined from the order by elementarity. That is a condition on the interpretation and not on the form of patterns [hand]; the order calculus does not have it in this form either. For the time being the levels have to be named, as ROADMAP.md says.

## Level × part, changed rows

The other rows are as in `benchmark-test/NOTE.md`.

| Level | 1 `Occ` | 2 `Least` | 3 `Compare` | 4 `Agree` | 5 `Recover` | Score 2 `Front` | `Common` |
|---|---|---|---|---|---|---|---|
| **All valid tapes**, charts in ℕ | F: `charts_occ` | **fails** under F: `valid_not_least` | **fails** under F | **fails** under F | open (RECOVER) | F: **`valid_front`** | one world |
| **Mixed**, base ε, charts in ℕ | F: **`mixed_occ`** | open (`MixedLeast`); the stem: `stem_least_copy` | least charts: open; ranks: `mixed_compare` | least charts: open; ranks: `mixed_agree` | open (RECOVER) | F: **`mixed_front`** | one world |
| **Order and addition of one measure** (`sums`), all index orders in `Type` | `sums_occ` | **fails** everywhere: `sums_not_least` | **fails**: `sums_not_compare` | **fails**: `sums_not_agree` | **fails**: `sums_not_recover` | along ω: `sums_front`; other orders: open | `sums_common` |

## Proposed text for ROADMAP.md (not edited here; not audited)

In the paragraph "The part that can be stated …", instead of "with constants as patterns every computable presentation of a linear order passes, and with ranks as constants Mixed would pass as soon as `MixedOcc` is proved (`tag_passes`, `mixed_tag`, `audit-26/scratch`)":

> with constants as patterns every computable presentation of a linear order passes, and with ranks as constants Mixed passes, which says nothing (`tag_passes`, `mixed_tag`, `audit-26/scratch`; `mixedOcc`). Asking for a finite relational language does not repair this: stage 0 meets the condition, the order calculus does not, and a finite language that carries the numbering of the points passes for every computable order (`zero_lang`, `order_not_lang`, `trail_passes`).

After the sentence on patterns with one moving map:

> Order with addition of one measure fails the first score along every index order (`sums_not_least`), has decidable occurrence along every index order (`sums_occ`) and the second score along ω (`sums_front`); recovery fails (`sums_not_recover`). Under total F all valid tapes, and Mixed among them, have decidable occurrence and the second score with charts as copies (`valid_front`, `mixed_occ`, `mixed_front`).

Row 2b, "Lacks": delete "A proof that recognition is `Computable` (`MixedOcc`);". Row 2b, "Has": add "recognition is `Computable` in the sense of mathlib (`mixedOcc`)".

## Not updated

The docstrings of `MixedOcc` and at the head of `RoadCrossRootMainBenchMixed` still say that `MixedOcc` and the computability of `front` are open. They are answered in `RoadCrossRootMainBenchOcc` and `RoadCrossRootMainBenchOccFront`.

## Build and audit

Official build of `RoadCrossRootMainBench`, `…OccFront` and `…SumLang`: 6916 jobs, EXIT 0 (`scratch/build-summary.log`). `scratch/AxOcc.lean`: 81 theorems, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. In existing modules only the docstring at the head of `RoadCrossRootMainBenchDef` was changed (warning about constants); in `benchmark-test/NOTE.md` the wrong sentence on pointed patterns was corrected and point 8 added. The new definitions (`sums`, `OfLang`, `consts`, `trail`) were not read by anyone else.
