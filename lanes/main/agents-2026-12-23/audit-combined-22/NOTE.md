# audit-combined-22: second reading of `restriction-table`

24 December 2026 · Claude (Opus 5.6), subagent, not the author of `RoadWeakBaseRet*` or of the older modules they use (`Res*`, `Rea*`, `Reb*`, `Ref*`, `Clt*`, `Clos*`). Author and reader are sessions of the same model.

Read: `restriction-table/PROOF.md` line by line; the definitions, statements and docstrings of the thirteen modules `RoadWeakBaseRet*`; the proofs of `resC_of_good`, `retC_*`, `woc_*`, `ret_iff`, `retM_iff`, `retF_iff`, `no_common_base` in full, those of `Box`, `Mrg`, `Low` only by statement (Lean checks them).

## Errors and gaps first

1. **No wrong theorem and no wrong step in the paper proof.**
2. **m = 0, left open by the author, is settled** [Lean, `scratch/AudRet.lean`]: `ResC 𝔐 0` holds in every model of RCA₀ (`resC_zero`): the empty tuple has one type, the table of {0, 1} with no places, the same over all orders. `WOc 𝔐 0` is "ω^(ω^ω) is a well-order", for the names over the names over ω (`woc_zero`), because names without seeds remain. So at m = 0 the equivalence would say just that `WOc 𝔐 0` holds (`retC_zero`); 0 < m in `retC_iff` is needed for this reason. In the lower bound the terms without a seed go to the point number 0; that is the place where m ≥ 1 is used. For ω^X, ω·ξ and β + ξ there are no terms without a seed, both sides hold at m = 0, and `ret_iff`, `retM_iff`, `retF_iff` rightly have no such hypothesis. In `retC_all` the condition 0 < m can be dropped (`retC_all'`).
3. **The ordinals have no twin of `ResC` in Lean.** `ResC` has word for word the form of `ResB`, `ResM`, and of `closed_parts` for `rep S`: a property of m points given by types, one finite list for all well-orders, the minimal tuples are the least tuples of these types, one of them below each tuple with the property. For the level `clos` the ordinal side has only `clos_names` (the property "is a copy of D at the chosen places", with a program for the list), not a theorem for any property of types. Nor is there a comparison for the usual numbers, as `Lsn.resB_nat` and `Lsn.resM_nat` for the other two. So "as the ordinals have it" is right for the form; the general statement for `clos` on ordinals is not a quoted theorem and should not be cited as one.
4. **Differences between paper and Lean:** besides the three listed in section 7 of the paper there is a fourth: in section 3 the bound N(d) is 0 if all parts are empty, in Lean it is at least 1 (`Bnd`). Both work.
5. **`no_common_base` states less than its docstring:** two names β, β′ with one term each. That they are 1 and ω is in the proof only. The page says this correctly.
6. No sentences for `retF_all`, `retC_std`, `retC_all`, as the author says.

## The definitions

| Definition | Reading |
|---|---|
| `EM m`, `WOm m` | pairs (u, s) with u < m, s any number, u first; the names over them are linearly ordered and no sequence of the model descends |
| `WOc m`, `WOcs`, `WOcq` | the same for the names `NmD` over `EM m`, over ω, over all pairs. A term is (a, list of marks), a = 0 for no seed, a = x + 1 for the seed x |
| `Hl D L s y` | y lists a closed set (`Pat`: 0, 1, with a sum its last cut, with a product its last factor) with all points of s, and each closed set with these points contains y. The least closed set, not the output of an algorithm; `hl_iff` proves that it is the set of beginnings, terms and marks |
| `Tyc D L s t` | t = (datum of this set, places of the points). The datum has the relations of section 3 of the page, "next mark" included |
| `Ptn D L m s` | m names over (D, L), any order, repeats allowed |
| `LeaT D L m t ρ` | ρ has type t, and no tuple of type t is smaller at any place. (`Reb.LeaT` is a different definition with the same last name.) |
| `ResC m` | for each set Θ of the model one list T of elements of Θ such that over *every* well-order both halves hold. T comes before the well-order, so one list serves for all |

**Control of `Tyc`** [Lean, `ren_of_typ`, `typ_of_ren`]: two m-tuples, m ≥ 1, also over two linear orders, have the same type iff one goes to the other by a renaming of the seeds and one of the marks, both increasing, the second keeping the mark number 0 and successive marks. (For the direction from a renaming to the type: the renamings are bounded-definable relations of the model.) This does not use the list of conditions `AxD`.

## The formulas

`womF`, `resF`, `resMF`, `rebFF n`, `wocF`, `resCF` have one free number variable, and `retSent`, `retMSent`, `retFSent n`, `retCSent` bind it by "for every m" outside of the equivalence. `tru_ret`, `tru_retM`, `tru_retF`, `tru_retC` say for each model of RCA₀ exactly `∀ m, … ↔ …`, for the closed sets with 0 < m. In `rebFF` the list comes after the well-order and β, in the other three before the well-order; this is the difference between `RebAt` and `ResB`, `ResM`, `ResC`. In `womF` and `wocF` the exponents, the names and their order enter as sets with "for all"; the sets exist, so nothing is vacuous (`sat_wom`, `sat_woc`).

## The paper proof

Checked by hand: Lemmas 2 to 4; both directions of Theorem A, with the three cases for N(d′) and N(d); Theorem B; Theorem C (m·(n + 1) copies, n standard); Theorem D; Lemmas 5 to 7, in particular that the largest seed of κ stands in the first term of a point, so that κ ≤ λ gives λ at least as many seeds; the measure (u; A; B); the counting of places in Q(z, N), with the cases a′ = a, a′ < a, and z′ a beginning of z.

## Checks

- `scratch/AudRet.lean`: exit 0; `scratch/AxRet.lean`: statements of the ten `Ret.*` and axioms of all fourteen names on the page against the official build, exit 0. All: propext, Classical.choice, Quot.sound.
- The author's kernel replay (13 modules, exit 0) was read, not repeated.
- Page `lanes/main/weak-base/EXPOSITION.md`: all fourteen daggers taken off, reader named, one sentence on m = 0 added. No dagger is left on the page.

## Texts

`ROADMAP-DETAILS.md`: "[Lean, `RoadWeakBaseRet*`, no second reader, …" becomes "second reader N:audit-combined-22"; this is part of the texts of `details-rep`, which rewrites the same paragraph.
