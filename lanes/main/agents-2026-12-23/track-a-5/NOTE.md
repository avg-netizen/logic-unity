# Track A: least arrows in place of `reached`, and an action that moves pairs in the relation R₂

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-track-a-5`. Continues `../track-a-4/NOTE.md`; section 4 of `../audit-29/NOTE.md` read the first four modules and agrees with section 1 here. ROADMAP.md was not changed, `Limit.Exact` was not worked on. All of this is [Lean] unless marked.

| Module (`lean/LogicUnity/CrossRepo/RoadCrossRoot…`) | Content |
|---|---|
| `MainTrackExt` | the laws `Least` and `LeastR`, what they determine, how weak they are (`any_blocks`) |
| `MainTrackExtClass` | classification of the families with well-ordered names (`classify`) |
| `MainTrackExtFive` | the laws for the five families, and for `moved` |
| `MainTrackExtOrd` | from ℕ to all orders: `extend_map`, `extend_onto`; the law fails over all orders |
| `MainTrackTwo` | the second clause of R₂ with maps; moving up above a wall, for both relations (`move_iff`) |
| `MainTrackTwoMove` | the families `towered H n`; pairs in the relation R₂ that move |

## 1. Common theory or common form: a common form only

* **For four of the five families the new law is empty.** With `LeastR` (values on the names that become marks) it holds because every name becomes a mark (`Laws.leastR`). `five_new` says nothing new about them.
* **With `Least` (values on the marks) the law is known for patterns of embeddings, tables and idempotents, where each name is a mark (`three_new`), and for the actions on patterns of resemblance (`moved_new`, `chained_new`, `towered_new`).** For the critical names (dilators) it is clear only if each critical name is a mark. That is a blocked question; I did not examine whether `Least` holds without it.
* **The laws are too weak for a theory.** To each family with the old laws one can add any well-orders: one below, one above, one behind each name; the laws stay true (`any_blocks`). The relations R₁ and R₂ do not occur in them.
* `LeastR` holds for patterns of resemblance because their names are well-ordered, and for the others because there is nothing to prove. These are two different reasons. No theorem is carried from one side to the other.
* `classify` uses an extra law, `Clean` (a name that an arrow sends to a mark is a mark). Whether it follows from the others was not examined. So `classify` is not a classification of the families in `five_new`.

## 2. What the laws determine

* Order, marks and `Least` determine the arrows (`arrows_unique`); with `LeastR` one also needs the arrows on the names that become marks (`arrows_unique_reached`). Supports and fresh products follow from the arrows and the order by the old laws. Nothing else is determined: the order between the marks is free.
* **Classification** (`classify`, `rail_laws`). Let the names be the ordinals below L, with marks m₀ < m₁ < … . The weaker laws, `Least` and `Clean` hold iff each arrow sends mₙ + ρ (below the next mark) to m_h(n) + ρ and fixes all other ordinals, and no arrow sends a mark to a mark with a smaller gap behind it. Every sequence of marks with gaps that do not decrease gives such a family (`Rail.of_mono`). `moved` has the gaps 1, `chained` the gaps `first`, `towered H n` the gaps `block n`.

## 3. All linear orders

* **Unique extension** (`extend_map`, `extend_onto`). Let G and K have the laws without `reached`, let every name of G come, over a larger order, from a name over ℕ (`Spread`), and let K have the support condition of a predilator (`Whole`; it implies `Spread`). Then each map between the parts over ℕ extends in exactly one way to all orders. If both have the support condition and the map is onto over ℕ, the extension is onto. So such a family is determined by its part over ℕ. `Spread` replaces `reached`; the law about least arrows is not used.
* Not shown: that a given family over ℕ has an extension to all orders at all. `chained` has one (`chainOrd`, track-a-4); for `towered` this was not done.
* **Over all orders the law about least maps fails for patterns** (`ord_least_fails`): over the empty order there is no mark, and `base` can go to a mark in ℕ, which is lower than itself. For the critical names the law is empty there too (`ord_least_critical`). So it is a law for ℕ only.

## 4. An action that moves pairs in the relation R₂

**It exists** (`towered_action`). For each n ≥ 1 the family `towered H n` over all ordinals below C has the weaker laws, `Least` and `Clean`; its arrows preserve and reflect R₁ and R₂; and there are names x < y with x ≤₂ y such that the omission of 0 moves both.

* `tip n` is the least ordinal that ends a chain of n+2 points in the relation R₂, `block n` the least ordinal ≤₁ `tip n`. The marks are block n · (k+1). They lie below `tip n`, since block n + tip n = tip n (`block_tip`).
* **Main lemma** (`move_iff`). Call μ a wall if no R₂-pair goes from a point up to μ to a point above μ. Then x ↦ μ + x preserves and reflects R₁ and R₂ on all positive ordinals. The marks are walls (`post_wall`), so all blocks are alike, for both relations.
* A block contains a chain of n+1 points in the relation R₂ (`block_chain`), and each ordinal below C is below some `block n` (`block_cofinal`). So every finite set of positive names has a copy, with the same relations, that is moved by some `towered H n` (`every_moves`). No single n serves for all.
* **Limits.** The two points of a pair lie in the same block and move together with it; the blocks do not change inside. The marks are related by R₁ and are never the lower point of an R₂-pair. Marks that are all related by R₂ are impossible (`marks_not_two`, from track-a-4). An action that moves the points of an R₂-pair by different marks was neither found nor excluded.
* `towered` has no rule on finite diagrams here and no version over all orders. The names between the marks never become marks, as in `chained`; that is not stated as a theorem for `towered`.

## Not covered

Whether `Clean` is needed; `Least` for the critical names; an extension of `towered` to all orders; R₂-pairs with points in two blocks; the values of `tip n` and `block n`; patterns with addition.

## Suggested text for ROADMAP.md (not edited)

Row TRACK A, in place of "Open: an action that moves a pair in the relation R₂": "Such an action exists (`towered_action`): blocks that contain chains of any given finite length in the relation R₂ move along a chain of marks, and both relations are preserved and reflected. In place of 'every name becomes a mark' all five families satisfy 'each arrow is the least strictly increasing map with its values on the names that become marks' (`five_new`), but for four of them this is empty and `any_blocks` shows that it is weak: a common form, not a common theory. A family with the support condition is determined by its part over ℕ (`extend_map`, `extend_onto`). Open: an action that moves the two points of an R₂-pair by different marks."

## Build

`scratch/build-summary.log`: official build 11019 jobs, EXIT 0. Audit `scratch/AxLib.lean` on the library modules: 201 declarations, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. Commits 0e0dd51, b936995.
