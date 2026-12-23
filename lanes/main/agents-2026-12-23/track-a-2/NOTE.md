# Track A over all linear orders

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-1222-claude-opus56-track-a-2`. Continues `../track-a/NOTE.md`. Three new modules, no existing module and not ROADMAP.md changed.

| Module (`lean/LogicUnity/CrossRepo/`) | Content |
|---|---|
| `RoadCrossRootMainTrackOrd` | `OrdFamily`, `OrdLaws`, `OrdMap`, `Whole`, `OrdCommon`; `ordLaws_iff`, `ordCommon_iff`, `OrdLaws.atNat`, `OrdLaws.whole_iff` |
| `RoadCrossRootMainTrackOrdForms` | forms of families over ℕ, the four families, well-foundedness, independence of the reuse law |
| `RoadCrossRootMainTrackOrdTests` | tests, also under I3 |

Total F (`Leveled`) is assumed throughout; other hypotheses are named. `Exact` is `Limit.Exact (root H)`, the open question of A-R1750 and A-R2354. "Dilator" is `Limit.CountableTest (root H)`: the critical predilator preserves well-orders.

## Wrong, weak or empty, first

* **Words do not act over all orders.** In `OrdFamily` the words act over ℕ only. A word does not commute with the relabellings (`plain_words_fail`), and over one point no name can be the value of the generator at the first mark (`no_arrow_over_point`). Arrows natural in the order exist under I3 (`Move`, with `natural_action`, `natural_levels`), but they act on the larger order of levels and lead out of the names (`arrow_leaves_names`). So `natural_action` does not give the critical names arrows over every order, as my suggestion after track-a assumed.
* **The support condition decides everything.** With only "a name depends exactly on its support" every family over ℕ has a form over all orders. With the condition of a predilator ("a name lives over its support", `Whole`) there is one family only, the critical names.
* Without `Whole` a form is not determined by its part over ℕ (`forms_not_unique`: the critical names over infinite orders only).
* `Exact` and "dilator" are not decided here. Three results are equivalences with them.

## 1. The laws

`OrdFamily`: for each linear order X (in `Type`) names with equality, order, finite support and the relation of independent copies; a map for each order embedding; marks and arrows of words over ℕ.

`OrdLaws H G`: over each X the names are linearly ordered up to equality; the maps are functorial, preserve and reflect order; **two embeddings agree on a name iff they agree on its support**; marks move under omissions and words as in the initial model; reuse, as in `Laws`; over some larger order each name is a relabelled mark; independent copies give the lower name.

* Supports are natural, by the laws: `OrdLaws.supp_map`.
* `OrdLaws.atNat`: the part over ℕ, with the relabelling that leaves out i as omission, has the laws `Laws`. `hasForm_iff`: conversely every family with `Laws` is the part over ℕ of a family with `OrdLaws`. Nothing is lost and nothing is added.
  **Remark (audit 20):** "nothing is added" holds over ℕ only. The form is not built from the data of the family: its names over X are critical names, chosen by the family's names over ℕ (`Laws.extend`), and other forms exist (`forms_not_unique`). So `hasForm_iff` says nothing about pins, tables or idempotents over other orders.
* [hand] The law "each name is a relabelled mark" is needed: the critical names with a copy of X on top, on which words act trivially, have the other laws and no map into the critical names.
  **Remark (audit 20):** checked [Lean], `../audit-20/scratch/VacOrd.lean` (`top_rest`, `top_no_map`). The example has also the support condition `Whole` (`top_whole`). So "with `Whole` there is one family only" depends on this law too, and it means one family up to natural isomorphism.

## 2. Which families have a form over all orders

| Family | form with `OrdLaws` | form that is also `Whole` |
|---|---|---|
| critical names | yes | yes (`dilators_whole`) |
| pins, tables, idempotents | yes (`four_hasForm`) | iff `Exact` (`four_whole_iff`) |

The reason: all names of these three are marks. If the mark n does not depend on the position i, `Whole` demands a name whose omission of i is the mark n. That it is a mark again is `Exact`. In general `Laws.whole_iff`: a `Whole` form exists iff the family has a name for every critical name over ℕ.

The form of a family F (`Laws.extend`) has as names over X the critical names that become, beside a copy of ℕ, relabelled names of F.

## 3. The common construction

* `ordLaws_iff`: **a family over all orders has the laws iff exactly one natural map leads from it into the critical names.** So `laws_iff` survives. The library had the opposite direction for predilators (`Faces.initial`: the critical predilator maps in one way into each predilator with such marks).
* `ordCommon_iff`: `OrdCommon` holds iff each family has the laws. `fourOrd_common`: it holds for the forms of the four families.
* `OrdLaws.whole_iff`: a family with the laws is `Whole` iff its map into the critical names is onto over every order.

**Well-foundedness.** It is used in none of the theorems above. `OrdLaws.wf_iff`: a family with the laws, whichever it is, is well-founded over every well-order iff the critical predilator is a dilator. So it holds for all families or for none, also for the forms of pins, tables and idempotents, although these are well-founded over ℕ under total F (`Laws.wf_of_marks`). It is enough to look at the critical names over ω₁ (`OrdLaws.wf_omega`, from `full_omega`). Over ℕ it follows for every family with the laws under I3 (`nat_wf`, from `natural_wf`).

## 4. The reuse law

`reuse_follows_iff`: **reuse follows from the other laws of `Laws` iff `Exact` holds.** If `Exact` holds, the other laws leave only marks (`OtherLaws.marks`), and marks have the law. If not, let the words act on marks as before and fix every other critical name (`still`): all other laws hold and reuse fails. So its independence is the same open question. [hand] The same change of the arrows works over all orders, since only the part over ℕ has arrows.

**Remark (audit 20):** checked [Lean], `../audit-20/scratch/VacOrd.lean` (`ordStill_laws`, `ordStill_reuse`).

Not settled: `Laws` does not list that arrows preserve order (it follows from the laws with reuse). Whether reuse is independent when that is added is open; `still` need not have it.

## 5. Tests

Too weak: families with one name fail over ℕ (`one_name_fails` with `OrdLaws.atNat`); `forms_not_unique`. Too strong: `plain_words_fail`, `no_arrow_over_point`, `arrow_leaves_names` (I3), and `Whole` for families of marks unless `Exact`.

Not covered: patterns of resemblance, ptykes, orders outside `Type`, more than one measure. I saw no simple attack on `Exact`.

## 6. Suggested text for ROADMAP.md (not edited)

"Over all linear orders (`RoadCrossRootMainTrackOrd`): a family has the laws iff exactly one natural map leads into the critical names; every family over ℕ with the laws has a form over all orders; pins, tables and idempotents have one with the support condition of a predilator iff `Exact`; well-orders are preserved by one such family iff by all."

## Build

`scratch/build-summary.log`: official build of the three modules, 10955 jobs, EXIT 0. Audit `scratch/AxO.lean`: 181 declarations in the new modules, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
