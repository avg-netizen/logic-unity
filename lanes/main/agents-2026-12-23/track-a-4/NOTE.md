# Track A: an action on patterns that moves related points

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-track-a-4`. Continues `../track-a-3/NOTE.md` and audit 25. Six new modules, all in the namespace `LogicUnity.CrossRepo.MainTrack.Chain`. ROADMAP.md was not changed, `Limit.Exact` was not worked on. All of this is [Lean] unless marked. `Leveled` (total F) is assumed only where words act (`chained`, `chainOrd`).

| Module (`lean/LogicUnity/CrossRepo/`) | Content |
|---|---|
| `RoadCrossRootMainTrackChain` | the marks first·(n+1), the pair base ≤₂ top, the relations between and around the marks |
| `…ChainTypes` | which chains exist below C; C as a supremum of finite chains |
| `…ChainMove` | `slide h` on the ordinals, the family `chained H` over the core |
| `…ChainDiagram` | diagrams over any linear order X, the rule, the pattern of a diagram |
| `…ChainValue` | least copies of diagrams; the rule moves the least copies |
| `…ChainFamily` | names with the points of X as parameters; the family `chainOrd H` over all orders |

**Answer.** Such an action exists for R₁ and cannot exist for R₂. The arrows are given by a rule on finite diagrams, they preserve and reflect R₁ and R₂, related points move, and all laws hold except "every name becomes a mark". That last law cannot hold for a family that has all ordinals below C as values and arrows that preserve R₁ (`core_no_laws`).

## Weak or empty, first

* **The rule is simple because the marks are simple.** It carries the block of points behind a mark along with the mark and changes nothing inside a block. This keeps the relations because a point inside a block is related by R₁ to points of its own block only (`inner_free`). The marks alone behave as the critical names do; nothing new is learned about these.
* **The action reaches only a small part of the core.** Low points and blocks have no two different points in the relation R₂. The only R₂-pair of a diagram is (base, top), the first one below C, and it does not move. All ordinals above the marks are fixed by `slide h`. No action that moves an R₂-pair was found or excluded.
* `chainOrd H` puts the critical names in as the index of the chain. So its marks have their laws from `ordCritical_laws`, not from patterns.
* For infinite X only the finite parts of the structure over X are shown to occur below C (`full_isPattern`), not the whole. Whether the values over a well-order X are well-ordered was not looked at.
* The rule needs no ordinals, but it is not a program in Lean: `Diag.map` is defined with a choice of the preimage, and the numbers `first`, `base`, `top` are defined as least ordinals with a property.

## 1. Chains below C

* **R₂**: a chain in the relation R₂ below C indexed by X exists iff X is finite (`two_chain`). The reason: C is the least ordinal below which there are such chains of every finite length (`core_least`, `core_long_two`). So the marks cannot be related by R₂, and the conjecture of track-a-3 fails in that form.
* **R₁**: X must be a well-order of type below C, and the chain is bounded below C (`Along.type_lt`, `Along.bounded`). Type ω+2 occurs (`one_chain`). Which types between ω+2 and C occur is open.
* `first` is the least ordinal that starts an infinite chain in the relation R₁, and the least ordinal below which there are such chains of every finite length (`first_long`, `first_least`). [conj] It is ε₀, the known bound for patterns of order 1.
* The marks are first·1, first·2, … . Mark n is ≤₁ exactly the ordinals from itself up to `top` (`mark_one`). Between two marks the relation R₁ is that of the ordinals below `first` (`inner_iff`). No point below a mark is the lower point of an R₂-pair (`low_two`).
* **Finite case, diagrams.** The pattern of k marks followed by base ≤₂ top has mark 0, …, mark k−1, base, top as least copy (`full_least`). For a chain of n points without this pair no exact least copy was computed, only the suprema above.

## 2. The rule

A diagram over X is a finite pattern `low` and a finite pattern `block x` for each x, all without R₂-pairs. For an order-keeping map e the block of x becomes the block of e(x), and points outside the range get the empty block. The pattern of the diagram on finitely many marks S has the relations given by cases (`rule₁`, `rule₂`).

* Always a pattern, and it occurs below C, for every linear order X (`full_isPattern`).
* Functor, with equality of diagrams (`Diag.map_id`, `Diag.map_comp`).
* Old points keep their relations (`rule_map`); the new points are the marks outside the range (`new_points`).
* **Least copies move with it** (`rule_action`): over ℕ, with the marks 0, …, k−1 before and 0, …, l−1 after, the value of the moved point is `slide h` of the old value. `slide h` sends mark n + ρ to mark h(n) + ρ.
* This does not contradict `value_map` (relabelling keeps the value): the rule adds the missing marks, and these change the values.
* All marks below k must be present for this. If some are missing, the same holds with the marks as constants (`least_of_marks`).

## 3. Laws, and the names between the marks

* `chained H` (names: all pointed patterns, values: all ordinals below C): `Frame` holds, the arrows preserve and reflect both relations, any two marks are related by R₁ (`chained_frame`, `chained_keeps`, `chained_marks`). So the case left open in `related_marks` does occur.
* **`Split` fails** (`chained_not_split`): a name between two marks never becomes a mark (`inner_unreached`), but an omission moves it iff it moves its mark (`inner_moves`). So `split_iff` does not describe this family.
* **What can be said about these names**: `slide h` is the least strictly increasing map that sends mark n to mark h(n) for all n (`slide_least`), and it keeps both relations (`slide_rel`). So the arrows on all names are determined by the arrows on the marks together with "least".
* Over all orders (`chainOrd H`): all laws of `OrdLaws` except `reached` (`chainOrd_frame`, `ordLaws_iff_ordFrame`), and the support condition of a predilator (`chainOrd_whole`). The critical names embed as the marks (`chainOrd_critical`). `reached` fails for each name inside a block (`chainOrd_unreached`), and such names are moved (`chainOrd_inner`).

## 4. The reading with parameters (audit 25)

`Named X` is a diagram with a marked point, where the marks x ∈ X are parameters. Its value is a pair (x,ρ), a low ordinal, `base` or `top`, so **it depends on X**. Two maps give the same value iff they agree on the parameter in it (`value_supp`). In `patOrd` all supports were empty; here they are not. Over ℕ the values are the ordinals of the least copies (`value_ord`). The relation R₁ is defined on values over every X, agrees with the rule (`one_value`) and is kept by all maps (`one_map`). So this reading and the chain are the same object.

## Not covered

Marks with R₂-pairs between or inside them; blocks with R₂-pairs; chains of type above ω+2; the values of `first`, `base`, `top`; a program for the least copies; patterns with addition. `words_walls` and `omissions_walls` of audit 25 were not needed.

## Suggested text for ROADMAP.md (not edited)

Row TRACK A, in place of "Open: an action that moves points in the relation R₁ to one another": "Such an action exists (`chained_action`, `rule_action`): a chain of marks in the relation R₁, with a rule on finite diagrams that carries the points behind each mark along; all laws hold except that names between the marks never become marks. With R₂ in place of R₁ it is impossible, since chains in the relation R₂ below C are finite (`two_chain`). Open: an action that moves a pair in the relation R₂."

## Build

`scratch/build-summary.log`: official build 11013 jobs, EXIT 0. Audit `scratch/AxLib.lean` on the library modules: 592 declarations, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. The file also checks that the coverings in `full_least` exist. In `RoadCrossRootMainTrackResCore` three docstrings were corrected after audit 25, no statement was changed.
