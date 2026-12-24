# clos-list: one finite list of types for all worlds, for the closed sets of names

24 December 2026 · Claude (Opus 5.6), subagent. No second reader yet.

Modules `lean/LogicUnity/CrossRepo/RoadWeakBaseClnOrd.lean` (337 lines) and `RoadWeakBaseClnNat.lean` (287 lines). No existing module was changed.

## 1. Errors, limits and missing things first

1. **"Kept and reflected by all shifts" is not enough as a hypothesis** [Lean, `shifts_no`]: "x is the mark number 2" has this property and has no list. The property has to be given by types, as in `ResC`; the same hypothesis, "it depends only on the pattern of a closed set around the points and their places in it", stands in `MainBenchMrp.closed_parts` for ω·ξ and β + ξ. So the theorem is word for word its twin. That types see less than embeddings is known there for ω² + ξ (`types_miss`). My first draft said that `closed_parts` has the weaker hypothesis; that was wrong.
2. **It does not follow from `clos_passes`, `clos_rep`, `clos_names`.** `clos_names` speaks of the copies of one pattern of facts at the chosen points; this is coarser than a type ({2} and {3} have the same facts and different types, `hull_differs`), and a property can consist of infinitely many types. The proof uses `in_hull`, `least_cp`, `low_inf`, `shf_ranges` and the finiteness of antichains.
3. **A list exists; no program for it is given.** Θ is any set, so there can be none in general. For the property "is a copy of D" `clos_names` has a program.
4. **Only the closure under the parts of the normal form** (`clos true`). For Carlson's closure (`clos false`) a point need not have a least closed set (`ca_no_least`), so this notion of type is not defined there; nothing is said about it.
5. **Universes.** `clos_list` holds for worlds of any two universes (θ in one, I in the other), but the list is chosen for each pair of universes. The comparison with ℕ is for θ in the universe 0; in `resC_iff` and `resC_exact` also I is in the universe 0 (`srv_worlds`: I in any universe).
6. Not done: `ResC 𝔐 0` in all models as a module. It was not needed: the theorem on the ordinals and `resC_nat` include m = 0. `resC_zero`, `woc_zero` and `retC_all'` stay in `audit-combined-22/scratch/AudRet.lean`, which the page cites.

## 2. Paper proof

**Setting.** A world w is a regular uncountable θ and a well-order I; its points are the points of the iterate of (order, addition) along I, that is the normal names over I. `Cl` is closure under the parts of the normal form. A *type* for m points is q = (D, s): D a pattern of closed sets, s : m → places of D. A tuple x of w *has the type* q if x = y ∘ s for a copy y of D in w whose range is the least closed set that contains the points of x. For a set Θ of types let Φ_w(x) say that x has a type in Θ.

**Theorem.** For every m (0 included) and every Θ there is a finite T ⊆ Θ such that in every world w: the minimal x with Φ_w are exactly the least tuples of the types in T, and below each x with Φ_w there is one of these.

It does not follow from `clos_passes`, `clos_rep` or `clos_names`: the first two speak of one pattern or of two, the third of one property for each pattern. The proof uses their ingredients.

1. *Every tuple has exactly one type.* `in_hull` and `cp_typ`; the increasing enumeration of a finite set is unique, and a copy is injective.
2. *The same places of any copy.* If some tuple has the type (D, s) and z is a copy of D in any world, then z ∘ s has the type (D, s). Let S be closed and contain z ∘ s. S ∩ range z is closed and finite; let t be its places. y ∘ t has the facts of z ∘ t, and "closed" can be read from the facts (`cp_typ`, `cp_of_copy`), so y ∘ t is closed, and it contains y ∘ s. So t meets all places, and range z ⊆ S.
3. *Least tuples.* If x has the type (D, s), D has a least copy c in this world (`least_cp`); c ∘ s has the type by 2 and is below x. So a minimal tuple of Φ is the least tuple of its own type.
4. *Shifts.* A shift F along an increasing map of the indices keeps and reflects types: it carries copies to copies, then 2; the converse by 1.
5. *The list.* In the world along ω the minimal tuples of Φ are an antichain in a finite power of a well-order, so finitely many. T is the set of their types.
6. *Finite I.* I is a beginning of ω, F the shift, its image is a beginning of the points along ω (`shf_ranges`). So x is minimal iff F x is, and x is the least tuple of q iff F x is, if q occurs in I.
7. *Infinite I.* Let F be the shift along the first ω indices. Each y in w has a tuple x along ω with the same facts and F x ≤ y (`low_inf`); applied to the closed set of y this x has the type of y at the same places. So the least tuples of a type are the images of those along ω, and the minimal ones too.
8. Below each tuple with Φ there is a minimal one, because the points are well-ordered.

**The property must be given by types.** It is not enough that the shifts keep and reflect it: they fix every mark, and a type does not say which mark ≥ 1 it is. "x is the mark number 2" is kept and reflected by all shifts, its one minimal tuple is this mark, but the mark number 1 has the same type. (The first draft of this note said 1 and 0; that is wrong: the relation "next mark" holds between the point 1 and the mark number 0, so the mark number 0 has a type of its own.)

**On ℕ.** For a well-order (D, L) on a set of numbers the coded names are the normal names over D (`Cod.dom_iff`, `Cod.order`), coded copies are copies (`cop_true`), coded closed sets are closed (`pat_true`). So two coded tuples have the same coded type iff they have the same type, and a finite list for the types gives one for the codes.

For lists: if T serves along ω, it serves in every world. The types in T that occur are then the types of the minimal tuples along ω (3 and 1), and this set serves everywhere by 6 and 7.

**Estimate before the work:** ordinals about 220 lines, comparison about 250, m = 0 about 80. **In fact:** 337 and 287 lines (with the counterexample and the equivalence, which were not in the estimate); m = 0 needed nothing of its own.

## 3. Results [Lean, no second reader]

Notation: a world w is a regular uncountable θ and a well-order I. `Ty m`: the types (D, s), D in `KPat true`, s : `Fin m → Fin D.size`. `HasTy q x`, `LeaTy q x` (x is the least tuple of the type q, place by place), `InTy Θ x`. `Srv I Θ T` (T serves for Θ along I): x is minimal with `InTy Θ` iff x is `LeaTy q` for some q in T, and below each x with `InTy Θ` there is x′ with `LeaTy q x′`, q in T.

| Name (`MainBench.Cln`) | Statement | Hypotheses |
|---|---|---|
| **`clos_list`** | for each Θ there is a finite T ⊆ Θ with `Srv` in every world | none on m or Θ; m = 0 and Θ infinite allowed |
| **`clos_parts`** | the same with least copies: the parts at the places of all copies of the patterns in T have the property; x is minimal iff x = c ∘ s, c the least copy of D, (D, s) in T; one of these lies below each x with the property | the same |
| **`closed_parts`** | the statement of `MainBenchMrp.closed_parts` with `clos true` in the place of `rep S`, for a property Φ of m points in all worlds | Φ(c ∘ s) → Φ(d ∘ s) for all copies c, d of one pattern, in any two worlds; no 0 < m |
| `inTy_inv` | the sets of types have the property in this hypothesis (and by the proof of `closed_parts` every Φ with it is a set of types) | both worlds arbitrary |
| `hasTy_ex`, `hasTy_uniq`, `ty_all` | each tuple has exactly one type | I a well-order |
| `hasTy_at` | the points at the same places of any copy, in any world, have the same type | the type occurs somewhere |
| `hasTy_shf` | shifts keep and reflect types | both orders well-orders |
| `srv_all` | a list that serves along ω serves along every well-order | none on T, Θ |
| `shifts_no` | for m = 1 there is a property that all shifts keep and reflect and for which in no world any set of types is a list | none |

| Name (`WeakBase.Cln`) | Statement |
|---|---|
| `tyc_true` | a coded tuple has the coded type t (`Ret.Tyc` in ℕ) iff the tuple of points has the type that t codes (`Tq`; `tq_ex`, `tq_left`, `tq_right`: each type has exactly one code, a code belongs to at most one type) |
| `minT_true`, `leaT_true`, `srv_true` | minimal tuples, least tuples of a type, and "A serves for Θ" are the same over (D, L) and over the points |
| **`resC_exact`** | for sets Θ, A of numbers these are equivalent: A serves for Θ, as `ResC` says it, along all well-orders of the model ℕ; along ω; the types of A serve for the types of Θ in all worlds |
| **`resC_iff`** | for each m: `ResC standard m` ↔ (for each Θ ⊆ `Ty m` there is a finite T ⊆ Θ that serves in all worlds). The proof is the translation and does not use that both are true |
| **`resC_nat`** | `ResC standard m` for every m, 0 included, from `clos_list` |

**What is compared.** Left: the pairs (D, L) that are well-orders of the model ℕ. In this model every set of numbers is there, so these are exactly the well-orders on sets of numbers, that is, up to isomorphism all countable ones, the finite ones and the empty one included (`cod_of`, `wo_true`). Right: all regular uncountable θ and all well-orders I of the universe 0, uncountable ones too. The two agree because a list that serves along ω serves everywhere. For other models of RCA₀ nothing is compared.

No statement needs a large cardinal; no hypothesis is empty (each tuple has a type, `iterate_nonempty`; examples in `scratch/AxCln.lean`).

## 4. What a second reader must check

- `HasTy`: the third clause, "each `Cl` set with the points of x contains the copy". That the range of the copy is itself closed is not in the definition; it follows from `cp_of_copy`.
- `LeaTy` compares only with tuples of the same type in the same world; `Srv` has the two halves of `ResC` in the same order.
- `Tq`: the datum `AxD` of the model and the pattern `Dp`, the places, and t being a pair.
- `SrvN` and `resC_srv` against `Ret.ResC` (there the list is given by numbers a < len T, here by the set `Ent T` of its entries).
- `closed_parts` against `MainBenchMrp.closed_parts` (`RoadCrossRootMainBenchNrpExt`), clause by clause.
- The step in `hasTy_at` where "closed" goes from z ∘ t to y ∘ t.

## 5. Checks

- Official build of both modules: `scratch/build-summary.log`, no error, no warning in them.
- `scratch/AxCln.lean`: 60 declarations, axioms only propext, Classical.choice, Quot.sound; statements of the main theorems. Exit 0.
- `leanchecker` on both modules: exit 0 (`scratch/kernel-summary.log`).
- No `sorry`, no `native_decide`; `mk_eval` (three small equalities of lists) by `decide +kernel`.
- Not checked: the texts of section 6 against anything but the statements above; whether `clos_list` is known in the literature (not searched, nothing claimed).

## 6. Suggested texts

Old and new texts in `scratch/corr.py`; each old text occurs exactly once in the committed file.
