# audit-combined-28: second reading of `clos-list` (`RoadWeakBaseClnOrd`, `RoadWeakBaseClnNat`)

24 December 2026, Claude (Opus 5.6), subagent; not the author of the modules. Read: commit 8da7dd7, both modules completely.

## Errors, weak points, missing

1. **No error found**, in the modules, in the note or in the paragraph of the RCA₀ page.
2. "Word for word" for `closed_parts` is right up to three things that the note names or that are harmless: the worlds are iterates and not ordinals; the hypothesis `0 < m` is dropped; `c ∘ q.2 ≤ x` stands for `∀ i, c (q.2 i) ≤ ρ i`, which is the same by definition.
3. `Ty m` also has pairs (D, s) that no tuple has, when the places s do not generate D. They do no harm: `LeaTy` and `InTy` are empty for them, and the list of `clos_list` contains only types that occur along ω.
4. The page does not say that θ is any regular uncountable cardinal and that the comparison with ℕ is in the universe 0. It is said in the note; for the page I think it is not needed.

## What was asked

* **`HasTy`, third clause:** "each closed S with the points of x contains the copy". With `cp_of_copy` the copy is increasing and its range is closed, so the range is *the* least closed set that contains the points of x [Lean, `scratch/Ctl.lean`]. The names are those of `Cl`, closure under the parts, as in `clos true`; the copies are by definition the copies of that level [`Iff.rfl`, same file].
* **`LeaTy`, `InTy`, `Srv`:** least and minimal place by place, compared only within one world and, for `LeaTy`, within one type. The first half of `Srv` gives the second (`srv_of`), since the points are well-ordered.
* **`SrvN` against `Ret.ResC`:** the same two halves in the same order; `ResC` counts the list by a < len T, `SrvN` takes the set `Ent T` of its entries, and `resC_srv` proves the change. `Θ ∈ 𝔐.sets` is no condition on ℕ, since this model has all sets of numbers.
* **`Tq`:** t is a pair; its first part is a datum of the model (`AxD`) that codes the pattern (`Dp`); the second a list of length m with the places. `tq_ex`, `tq_left`, `tq_right`: each type has exactly one code, and a number codes at most one type. `Im m A` forgets the numbers in A that are no codes; so does `ResC`, because `Tyc` asks for a code (`tyc_q`).
* **The step in `hasTy_at`:** z ∘ t lists the closed set S ∩ range z in increasing order, so its pattern is a pattern of closed sets (`cp_typ`). y ∘ t has the same facts, hence the same pattern (`typ_eq`), and each copy of such a pattern has a closed range (`cp_of_copy`). So "closed" is not carried over as an assumption; it is read from the pattern. That z and y agree on all facts, not only on those listed, is `copy_same`, which uses that the pattern lists all facts (`Canon`). The step is right.
* **`clos_list`:** T is chosen before the world w; θ and I are arbitrary. m = 0 and Θ infinite are included. Finite I: the world is a beginning of the one along ω; infinite I: each tuple has an image from ω below it. I followed both halves in `lis_min`.
* **`srv_all`:** T is any set of types, not only the list of `clos_list`. Both inclusions are used in `resC_exact`.
* **`shifts_no`:** the property "x is the mark number 2"; no set T at all, finite or not, is a list, and in no world. It breaks the hypothesis of `closed_parts`, as it must [Lean, `Ctl.lean`]. The remark that the mark number 0 has another type than the mark number 1 is right [Lean, `Ctl.lean`].
* **`resC_iff`, `resC_exact`, `resC_nat`:** `resC_iff` translates in both directions and does not use `clos_list`; `resC_nat` is `resC_iff` with `clos_list`. A well-order of the model ℕ is a well-order in the usual sense (`wo_true`), since the model has all sets of numbers.

## Checks

`Ctl.log`: 63 declarations, only `propext`, `Classical.choice`, `Quot.sound`; exit 0 (the note has 60, counted without internal ones). `kernel.log`: kernel replay 2 of 2, exit 0.

## Suggested text

None, except the reader's name where `ROADMAP-DETAILS.md` says that `clos-list` has none.
