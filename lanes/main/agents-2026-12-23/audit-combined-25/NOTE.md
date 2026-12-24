# audit-combined-25: second reading of one-list

24 December 2026, Claude (Opus 5.6), subagent. Read: `RoadWeakBaseOnl{Map,Srv,Gap,Two,Sen,Std}` (commit c8f796d) and `../one-list/NOTE.md` (07ea8ea, with the corrections of d88919f). Definitions, statements and formulas in full; the proofs of `Map`, `Srv`, `Two` and `Std` followed step by step, `has_of_gaps` in `Gap` only in its statement. Reader and writer are sessions of the same model.

**Result: no error**, in Lean and in Theorem 4 (hand). The daggers of `Onl.one_list_all`, `Onl.one_list_iff`, `Onl.iff_prv` on the weak-base page are off.

## Where I read my own definitions

`Srv`, `rebAt_iff`, `srv_ini`, `no_common` (`RefDep`) and `no_common_base` (`RetDep`) are mine. `Srv` was read by `audit-combined-17`, `no_common_base` by `audit-combined-22`. So for `Srv` this note is not a second reading. New here is only: `RebAt D L B m` is by definition "for each Θ there is a T with `Srv`" (scratch), so `Com2` compares lists for the restriction theorem itself. The proofs about `Srv` in `OnlSrv` and `OnlTwo` are B's.

## Missing or to be said more exactly

1. `Has1` is the older `OccB` (`OccDat`) under a new name, equal by definition (scratch). "Pattern" in the texts is a datum of a closed tuple.
2. `Gp D L B j` is defined for every j; for j > len B it is the lowest gap again. `samP_iff` and `LowG` use only j ≤ len B, so nothing is counted wrongly.
3. `Many` counts elements in the sense of the model. "Infinitely many" in the texts means g elements for each number g of the model.
4. *Theorem 4, step (1):* if the first exponent of pⁱ is above b₀, then pⁱ⁺¹ = pⁱ. So the list of the pⁱ becomes constant there; the closed set is finite all the same.
5. *Theorem 4, step (3):* "the exponents below e" include terms of β below e, and these, too, go to elements of the lowest gap. This is allowed, as the step says: nothing compares them with terms of β.
6. *Theorem 4, step (4):* two choices of q are used. For "e is the first element of its gap" change e. For "all smaller exponents lie in the lowest gap" keep e: if the largest exponent below e is not in the lowest gap, q is smaller at this place.
7. The last paragraph of section 4 ("What one point does show") has only hints at proofs. I checked that the pairs of points compare as needed, not each type. It is no theorem.

## The questions, one by one

| Name | What it says | Verdict |
|---|---|---|
| `SamP`, `Wld` | the same data have copies; a well-order, a name, least copies for closed tuples | right; `Wld` follows from BΣ⁰₂ (`lea_iff`) |
| `Gp`, `Many`, `SamT`, `LowG` | gap j, g elements, equal terms at the same places, all gaps but the top one | right; gap between equal terms empty, β = 0: gap 0 is the whole order (scratch) |
| `Com2` | for each set Θ one list for two points for both | right |
| `srv_same`, `srv_bsig2` | the same patterns, so the same lists, every m | right; types in T that do not occur are allowed and need no hypothesis |
| `samP_iff` | for linear orders | right |
| `srv_top` | the list of the world with the larger top gap serves the other | right, one direction only |
| `terms_of_lists` | uses β, β′ ≠ 0, top gaps not empty, `Wld` | right |
| `gap_of_lists` | uses `SamT` and `Wld`, nothing on top gaps | right |
| `one_list_iff`, `one_list_all` | under `RebB`, which gives BΣ⁰₂ | right; `one_list_all` for every m |
| `same_prv`, `gaps_prv`, `iff_prv` | `tru_same`, `tru_gaps`, `tru_iff` show in each model what the sentences say: these statements, with sets of the model | right |
| `liesM_true`, `liesB_true` | last part of `Lies`, for patterns with at least one point, worlds with names | right; not all of `Level.Lies`, as the docstring says |
| `fewM_true`, `fewB_true` | n > 0; bijection onto the families that are not empty on the worlds with names; for β + ξ one β | right |

**Theorem 4 (one point).** Right. The hypothesis "infinite lowest gap" is used in (3), to have room for all exponents below e, and in (5), to compare X₀ and X₀′; BΣ⁰₂ in (4) and (5), for least points and for the set X₀. The example with 1 and 2 elements in the middle gap meets the hypotheses, and by `gap_of_lists` it has no common lists for two points.

## Checks

`scratch/Aud25.lean`: exit 0; axioms propext, Classical.choice, Quot.sound. B's kernel replay log has exit 0 for the six modules; not repeated.

## Texts

**ROADMAP-DETAILS.md**, in the passage on common lists, "no second reader yet" for `RoadWeakBaseOnl{Map,Srv,Gap,Two,Sen}` and for `Onl.liesM_true` … `Onl.fewB_true` becomes "second reader `lanes/main/agents-2026-12-23/audit-combined-25/NOTE.md`".
