# Track A and patterns of resemblance

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-1415-claude-opus56-track-a-3`. Continues `../track-a/NOTE.md`, `../track-a-2/NOTE.md` and audit 19. Four new modules, no existing module and not ROADMAP.md changed. `Limit.Exact` was not worked on. All of this is [Lean] unless marked. `Leveled` (total F) is assumed wherever words act.

| Module (`lean/LogicUnity/CrossRepo/`) | Content |
|---|---|
| `RoadCrossRootMainTrackRes` | names of patterns over any linear order, values, relabelling, coverings |
| `RoadCrossRootMainTrackResFrame` | the laws without "every name becomes a mark"; complete description |
| `RoadCrossRootMainTrackResCore` | families over the core; the refutation; an action of the words on patterns |
| `RoadCrossRootMainTrackResCommon` | five families with the weaker laws; agreement of cores as "exactly one map" |

## Weak or empty, first

* **The weaker laws are empty on most names of patterns.** They hold for patterns and for our four families (`five_laws`), but they say nothing about a name that no arrow moves: any two linear orders can stand below and above the critical names (`any_ends`). In our example for patterns only the names of β, β+1, β+2, … move. So this is no common theory of the five families.
* **The action on patterns is not a rule on diagrams.** The arrow computes the new ordinal and then chooses some pattern with this value. No program is claimed.
* **"One map" is a common form, not a common object.** For patterns the uniqueness comes from the words "initial segment" (`cores_one_map`), for our families from the arrows (`laws_iff`). Nothing connects the two targets.
* The premise "patterns of resemblance have no moving maps" is false as it stands: `core_two_maps`. What is true is `core_no_laws` and `no_critical_point` below.

## 1. What the library has

| Patterns | Where they occur | Embeddings | Core and names |
|---|---|---|---|
| **pure, order 2** (≤, R₁, R₂; no zero, no sum) | `patterns_occur`, `finite_sets_are_patterns` | coverings (`Str.IsCovering`), exact copies (`Str.IsIso`), exact parts (`Str.Exact`, `least_copies_agree`) | core = ordinals below C (`core_is_segment`); names `PointedPattern` with value `iota`, comparison `pointed_compare`, on numbers `numbers_compare`; codes without a marked point `test_is_right` |
| pure, order 1 | `PureOrder1Pattern` over ℕ (`RnCarlson2001PureOrder1Eps0`) | subpatterns, correct and exact ones (`gVal_eq_of_exact`) | values `gVal` between 1 and ε₀; no comparison theorem looked for |
| additive, order 1 and 2 | `RnCarlson2001Order1Patterns`, `RnCarlson2001Sec5Core`, `RnCarlson2009AdditiveCore` | generated and exact subpatterns; coverings | isominimal core; not used here |
| codes of order n | `OriginalProblems.Patterns.pattern n` | `covers` | WQO under coverings only for n ≤ 2 (`orderN_wqo_covers_iff`) |
| other hierarchies | `SoundHierarchy` | coverings into them | cores agree (`cores_agree`) |

The names of theorems without a module are those of `RoadCrossRootMainStage0`. Below, "pattern" is the first row. The other rows were read in headers and statements only.

## 2. The laws, one by one

Name: a pattern on finitely many points of a linear order X with a marked point (`PatName X`). Value: the ordinal of the point in the least copy; over ℚ it is `iota` (`value_eq_iota`). Same, below: equal, smaller values.

**Reading A: the arrows relabel the points.** `value_map`: relabelling never changes the value.

| Law | for patterns |
|---|---|
| equality, linear order, arrows respect both, identity and composition | hold (`patOrd_rest`) |
| a name depends exactly on its support | holds, with empty supports |
| fresh product = lower name | holds by definition |
| marks move as the critical points do | **fails** for every choice of marks, words, supports and fresh products (`patterns_ord_fail`; over ℕ `patterns_fail`) |

The reason: under the laws the omission of 0 moves every mark (`slot_zero`), and every name is moved by some omission (`Laws.skip_moves`).

**Reading B: coverings between patterns.** They can only raise the value (`value_covering`). A total arrow on all names does not come from one covering. A compatible system of coverings gives a map of the core that preserves R₁, so reading C and `core_no_laws` cover it [hand; remark of audit 25].

**Reading C: any maps of the core that preserve R₁.** Let F be any family whose names have exactly the ordinals below C as values, with equality and order of the values (`OverCore`), and let all words and omissions preserve R₁ (`Keeps`).

* `core_no_laws`: **F does not have the laws `Laws`**, whatever arrows, marks, supports and fresh products are.
* `core_some_unreached`: if all other laws hold, the law that fails is "every name becomes a mark".
* Proof idea: take a ≤₁ b, a < b, and move both to marks m < n. The word with critical point n fixes m and sends n as high as one likes, so m ≤₁ everything in the core. But above each ordinal below C there is a wall (`core_wall`).
* `no_critical_point`, without laws and without total F: if for every c < C some map that preserves R₁ below C fixes a and sends b to c or higher, then not a ≤₁ b. This is the precise obstacle: a critical point whose images are cofinal in the core.

**All other laws can be had together** (`moved_frame`, `moved_split`, `moved_keeps`): the words act on β, β+1, β+2, … as on the critical points and fix every other ordinal. The arrows preserve and reflect R₁ and R₂. This works for β = 0, and for β = a+1 with a ≤₁ a+ω, which exists below C. In the second case the fixed point a is ≤₁ every point that moves (`moved_related`).

`related_marks`: if in such a family one mark is ≤₁ a later one, it is ≤₁ all later marks. It can happen: `chained_action` in track-a-4.

Without the condition on R₁: a family over the core with the laws would have a name that is no mark (`core_marks_stay`); no such family is known. I stopped there, because more would touch the blocked question.

## 3. Weaker laws

`Frame`: `Laws` without `reached`, with transitivity and "words preserve order", which otherwise follow. `Split`: every name becomes a mark or is fixed by all arrows.

* `laws_iff_frame`, `laws_iff_split`: `Laws` = `Frame` + every name becomes a mark = `Frame` + `Split` + no fixed name.
* `Frame.part_laws`, `Frame.part_map`: the names that become marks have all laws and map in exactly one way into the critical names.
* `split_iff`: a family has `Frame` and `Split` iff it maps into "a linear order below, a family with `Laws`, a linear order on top"; the two orders are arbitrary.
* `five_laws`: all five families have `Frame` and `Split`; the four have `Laws`, the patterns do not.

So the content is that of `laws_iff` for the names that move, and none for the others. As with `common_iff`, a common object for several families adds nothing to the laws of each one.

## 4. What a common statement could look like

* `laws_iff`: a family with the laws has exactly one map into the critical names.
* `cores_one_map`: the core of every hierarchy (`SoundHierarchy`) has exactly one map into the core of R₂ among the maps that preserve and reflect order, R₁, R₂ and have an initial segment as values. It is the categoricity theorem of the library with uniqueness added. `cores_full`: for R₂ itself it is onto.
* `core_two_maps`: without "initial segment" uniqueness fails, already for the core of R₂.

[hand] So a statement for the whole list of the charter would be: each kind of family has a universal member, and finite data decide equality and order there. It would be a list of theorems of one form. Ptykes were not looked at.

[Settled in `../track-a-4/NOTE.md`: with R₂ this is impossible for infinite X (`two_chain`); with R₁ it works.] A real action on patterns would take a chain of points in the relation R₂, indexed by an order X, as marks, and let maps of X act on all patterns around the chain. `related_marks` says what such marks look like if the arrows preserve R₁: they are bounded below C. Then the names above and below stay fixed or must move with the chain. This is the next target I would suggest.

## Not covered

Patterns with addition, of order 1 or of order above 2; ptykes; programs for the arrows; whether both halves of `Keeps` (words and omissions) are needed; an action in which the moving marks are in the relation R₁ to one another.

## Suggested text for ROADMAP.md (not edited)

Row TRACK A, in place of "an action of words on patterns of resemblance": "Patterns of resemblance (pure, order 2) cannot have the laws with arrows that preserve R₁ (`core_no_laws`): not every name becomes a mark. All other laws can be had, by an action that moves the points β+n only (`moved_related`); these weaker laws say nothing about the names that stay fixed (`split_iff`). Open: an action that moves points in the relation R₁ to one another."

## Build

`scratch/build-summary.log`: official build of the four modules, 11007 jobs, EXIT 0. Audit `scratch/AxLib.lean`, run on the library modules: 278 declarations in them, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. The same file checks that the hypotheses of `core_some_unreached` can be met, and that the words do move names.
