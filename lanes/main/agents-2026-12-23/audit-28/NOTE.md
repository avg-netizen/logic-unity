# Audit 28: the action that moves related points; Mixed, valid tapes and addition in the completion test

23 December 2026, Claude (Opus 5.6). Read: `RoadCrossRootMainTrackChain{,Types,Move,Diagram,Value,Family}` (6c591e6, 72c28fd) with `track-a-4/NOTE.md`; `RoadCrossRootMainBench{Occ,OccTab,OccFront,Sum,SumLang}` (adf9dc4, ac72ec0) with `mixed-occ/NOTE.md`; the sentences on both in ROADMAP.md. Definitions and statements were read in full, proofs only where a statement depended on them. **No definition and no theorem is wrong**; `slide_least` and what it rests on are right. Checks: `scratch/{Chain,Lang,Tag28}.lean`, usual three axioms. The literature was not opened.

New: module `RoadCrossRootMainStageThreeIter` (`Page.increasing`, `start`, `iterate_small`, `iterate_delta`; official build EXIT 0, 3732 jobs), cited on the page `lanes/main/stage-3/EXPOSITION.md`; the name check of the page runs again (139 names, 56 modules). There `nlt_iff` had become ambiguous through a newer module and is now `MainMeasCalc.nlt_iff`.

## Wrong or misleading

1. **ROADMAP, row TRACK A: "With R₂ in place of R₁ it is impossible" says too much**, and the same row lists an action that moves an R₂-pair as open. `two_chain` excludes only that infinitely many marks are pairwise in the relation R₂. An action that moves a pair in R₂, with marks that are not related by R₂, is not excluded.
2. **`chained` contains the critical names only if each of them is a mark, which is not known.** Its marks are the numbers 0, 1, 2, …, and a name becomes a mark only if its value is a mark already (`reached_iff`) [Lean, check]. So a map of the critical names into `chained H` exists only under that condition (`critical_in`) [Lean, check]. "Names between the marks never become marks" is therefore too weak: the names below `first`, `base`, `top` and everything above never do either. Only `chainOrd` contains all critical names, because they are put in as its index.
3. **`chainOrd` is not `chained` over all orders.** Section 4 of the note says "this reading and the chain are the same object". That holds for `Named ℕ` (values are ordinals below C, `value_ord`), not for `chainOrd H` over ℕ: there the index is the set of critical names over ℕ, and its values are pairs, not ordinals. Whether they can be placed below C is not shown.
4. **"Any two marks are related by R₁" in `chainOrd_related` means the relation `Val.one`**, which is defined by cases on pairs. It is R₁ of ordinals over ℕ, for all values with entries below `first` (`one_ord`) [Lean, check], and on finite parts over any order (`full_iso`). Over an infinite index it is a definition.
5. **Three docstrings say more than their theorems.** The facts are proved elsewhere.
   - `rule_action`: "both have `lab` as least copy; the old points keep their relations". The statement has the least copy only for the new pattern (the old one: `full_least`), and no relations (`rule_map`).
   - `chained_action`: "preserve and reflect R₁ and R₂". The statement has only "preserve R₁" (the rest: `chained_keeps`).
   - `chained_action`: "some name between the marks moves". The statement has only "`Split` fails" (the rest: `inner_moves`).
6. **ROADMAP, "Where this is going": "recovery is open" for order with addition is out of date.** Commit 6237b87 has `sums_not_recover` (not audited here). The stale docstrings on `MixedOcc` and `front` were corrected in the same commit.

## 1. Is the rule a rule on finite patterns?

**Yes, the rule itself; no, the family `chained`.**

- I listed all constants on which the definitions rest (proofs left out). `Small`, `Diag`, `Diag.map`, `Pt`, `rule₁`, `rule₂`, `full`, `Named`, `Named.map` use neither ordinals nor R₁ nor total F [computation, `scratch/Chain.log`]. That the rule gives patterns is proved through ordinals (`full_isPattern`), which is no objection.
- `Named.value` and `Val.one` do use ordinals. So over all orders the arrows are given without ordinals, but *when two names are equal, and which is smaller* is defined by least copies below C.
- `chained` is defined on the ordinals: `act c p` is some chosen name whose value is `slide` of the value of p. It is the rule wherever the value of p is the value of a point of a diagram (`act_rule`) [Lean, check; the library has the parts, `rule_action` and `chained_act`, but not this sentence]. These values are the ordinals below some mark, `base` and `top` (`low_named`, `block_named`). All other names are fixed because `slide` is defined so; no rule on patterns stands behind that.
- A `Diag X` may have infinitely many non-empty blocks. Finite is only `full D S`, for a finite set S of marks.

## 2. Is `two_chain` right in its words?

Yes. For a linear order X in any universe: a strictly increasing map from X to the ordinals below C, with R₂ between any two values in their order, exists iff X is finite. `core_long_two` and `core_least` together say that C is the least ordinal with chains of every finite length below it. `Along.type_lt` is stated for X in `Type`, which is no loss, since such an X embeds in C [hand].

## 3. Is the action more than critical names with blocks attached?

No, and `chained` is less.

- **The values.** Over X they are a low part `first`, then for each x a block of length `first`, then two points: the order type is first·(1+X) + 2 [hand, from `Val.enc`, `low_named`, `block_named`]. So `chainOrd` is this very simple functor, applied to the critical names. All its laws come from `ordCritical_laws` and the lexicographic order.
- **The words play no part in the relations.** `slide h` keeps R₁ and R₂ for every strictly increasing h: ℕ → ℕ (`any_move`; it is `slide_rel`) [Lean]. Total F enters only through which h come from words. The laws of `chained` come from the laws for numbers and `slide_comp`.
- **What is new** is one fact about the core: below C there are infinitely many points, pairwise in the relation R₁, that can be moved by every increasing map of their numbers without changing R₁ or R₂ anywhere below C. This refutes the guess that related points cannot move. It gives no link between the words and the patterns.

`slide_least` is right: among the strictly increasing maps of the ordinals that send mark n to mark h(n), `slide h` is the least. The proof uses only that such maps never lower an ordinal and that a block is an initial segment above its mark. It says nothing about R₁.

## 4. Mixed, valid tapes

- `mixedOcc` is about the right set: `InLanguage epsStep P` says that P is the tape of a legal term over the base ε. The theorem is the computable parser with `decode_spec`; no hypothesis.
- `front_computable`: `front H` is the old function, `Computable` in the sense of mathlib. Total F gives only that the searches end.
- `valid_front`, `mixed_front`: right. The points of these levels are natural numbers, so the names in `Front` are trivial, and the second score says exactly that a program lists the minimal charts (`front_nat`) [Lean, check].
- These levels have one world. So part 4 of the test (agreement) says for them only that least copies exist (`one_world`) [Lean, check].
- `mixed_tag mixedOcc` type-checks (`scratch/Tag28.lean`), so the sentence "with ranks as constants Mixed passes, which says nothing" is right.

## 5. Order and addition; finite languages

- `sums` has the facts and the copies that the words name. "Along every index order" means every linear order in `Type`, finite and empty ones included. `sums_front` is only for ω, as ROADMAP says.
- `OfLang` is what the note says. It is weak on purpose: the relations of a world are arbitrary, and nothing links the relations of two worlds.
- `order_not_lang` is right. The reason is that the patterns without seeds are constants.
- `trail_passes` is right, for the points x 0, x 1, … . **Exact copies do not help either:** if every fact is asserted or denied, `trail` has the same copies (`trail_exact`) [Lean, check]. So stage 0 is not set apart from the trick by having exact copies.

## Proposed text for ROADMAP.md (not edited here)

Row TRACK A, from "An action that moves points related by R₁ exists too" to the end:

> An action that moves points related by R₁ exists too (`chained_action`, `chained_keeps`): infinitely many marks below C, pairwise in the relation R₁, can be moved by every increasing map of their numbers without changing R₁ or R₂; the points behind each mark move with it, by a rule on finite diagrams without ordinals (`rule_action`), and the action is the least increasing map with its values on the marks (`slide_least`). All laws hold except that only the marks themselves become marks. It gives no link between words and patterns: the critical names enter only as the index of the marks (`chainOrd`). Infinitely many marks cannot be pairwise in the relation R₂, since chains in R₂ below C are finite (`two_chain`); an action that moves an R₂-pair is not excluded by this [Lean, audit 28].

"Where this is going": replace "recovery is open" by "recovery fails (`sums_not_recover`, not audited)"; replace the first "[not audited]" by "[audit 28]"; replace "`trail_passes`; not audited)" by "`trail_passes`; audit 28), also with exact copies (`trail_exact`, `audit-28/scratch`)".

Row 2b needs no change.
