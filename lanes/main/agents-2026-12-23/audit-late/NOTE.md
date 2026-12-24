# audit-late: second reader for all-lengths, mover-maps and agree-gap

23 December 2026, Claude lane (Opus 5.6). No module and no page was changed. Grades: [Lean] = own check in `scratch/` or theorem of the lane; [read] = proof read line by line; [hand] = argued here only.
Own checks: `scratch/Audit.lean`, `scratch/Nam.lean` (axioms: propext, Classical.choice, Quot.sound; no `sorry`).

## What is wrong or too strong

No false theorem and no empty reading was found. The points are in sentences about the theorems.

1. **mover-maps: "worlds with different movers do not agree (`nam_not_agree`)" is false as a general sentence.** The theorem is `¬ ∀ w w', nam.Agree w w'`: *some* two worlds do not agree. The proof has one pair, both on the ordinal ω + 2, with z ↦ z + 1 and "z below ω, z + 1 above". On the ordinal 1 two worlds with different movers do agree (`nam_agree_example` [Lean]). The sentence stands in ROADMAP-DETAILS (correction 7), in the lane's NOTE ("Weak, missing, open" 2 and the proposed text), and in two comments of `BenchMmpMap` (heading and before `nam_not_agree`).
2. **mover-maps: "the maps carry no information of their own" says more than `mmp_expand`.** Proved is: a pattern with named maps has the same copies as the pattern without them; so the named maps add no condition on the copies. Two things are not covered by the phrase.
   (a) *Which* maps are named is not determined by the points. `mmp_rep` (2) counts diagrams as equal only if they are isomorphic with the maps, and there are different patterns with the same points and the same copies (`same_copies` [Lean]). The names are a label.
   (b) What is determined beyond the named pairs is the action of the *least* movers (`words_order`), not of any mover that contains the pairs. The lane's NOTE says this; the short sentences do not.
   Corrections 2, 3, 6, 8. The question to the user should have the exact form.
3. **all-lengths: "The theorems for ω·δ = δ are special cases now" (NOTE, section 1) holds only in part.** Contained in the new ones: existence, well-foundedness, comparison, stages of stages, `agree`, `agree_club`. Not contained, because the old conclusion says more:
   - `UltrapowerLevel`, `UltrapowerTheta` (PlainMore): δ' = ω^(ω^a') with a' a **limit**. New: δ' a limit, or (`ClosedUltrapowerLevel`) a' > 0.
   - `Cld.ultrapower_level`, `Cld.ultrapower_theta`: ω·δ' = δ'. New: δ' a limit.
   - `theta_closed`: closed δ give closed δ' at length θ. There is no new plain statement for this.
   The author claims in Lean only the three that hold (`compareTheta_of_limit`, `iterates_exist_of_limit`, `iterates_wf_of_limit`), so the old modules are still needed. The heading "The earlier statements are special cases" in `PlainAleProof` is too wide in the same way.
4. **all-lengths: the comment on `ClosedUltrapowerLevel`, "(For limits a this is `UltrapowerLevel`.)", is wrong.** `UltrapowerLevel` also says that a' is a limit and that κ goes to κ'. The new statement leaves out both. That κ goes to κ' can be added, since the level is unique: `closed_kap` in `scratch/Audit.lean` [Lean]. For a' a limit the old theorem is needed.
5. **all-lengths: "For successors δ there is no ultrapower at all" (NOTE, first lines).** `succ_no_ultrapower` is about one step with functions in L_δ[V], and 0 < κ < δ. In the sense of `IsIterate` each structure, also L_{d+1}[V], is an iterate of itself along the empty order (`self_iterate` [Lean]). ROADMAP-DETAILS has the right sentence.
6. **EXPOSITION is behind the theorems**: section 1 gives ω·δ = δ as the condition for iterates and comparison, and section 3 lists all limits δ with ω·δ ≠ δ as open. Corrections 10, 11. STATE.md has the same open point; correction 13.
7. **ROADMAP, row ONE MEASURE (a): "Proved for all limits δ"** does not say that the iterates have to be well-founded. Correction 4.
8. ROADMAP-DETAILS on `iter_copy`, `stage_points`, `stage_copy` leaves out the hypotheses: V normal at δ, ω·δ = δ, and for the stage that it is well-founded. Correction 7.
9. Small: "so it is in L_{d+2}[V] (`exists_Y`)" in the table of the all-lengths NOTE is not in the theorem. `exists_Y` says: Y is in L_δ[V] for each limit δ > d. Nothing depends on it.

## Not checked

- **A:** the modules made by script from the ω·δ = δ case (`Los`, `Iter`, `Theta`, `Seed`, `Maps`, `Dir`, `Rel`, `Diag`), except the parts named below; `Stage`, `Tail`, `Agree`, `Name`, `Omega` only in part. Whether δ = κ + ω² gives κ' + ω² (the author lists it as open).
- **B:** the older theorems it uses (`mrp_rep`, `mrp_uniform`, `scales_iff`, `min_parts`) only by statement; whether decision 7 accepts such a level is not a question for a reader.
- **C:** `Len` before line 60; `agree_iff`, `agree_up`, `level_of_elm`, `wf_down` and the other older lemmas only by statement. That a V with μ of cofinality ω exists is not shown in the lane and was not examined; the roadmaps say "if".
- Kernel replay was not repeated. No literature was compared.

## A. all-lengths

**Statements (`PlainAle`), read against `PlainMeas` and `PlainMore`.** All use the older definitions `NormalFor`, `IsIterate`, `IsUltrapower`, `lev`, `clubSets`; one is new, `IsClub`.
- `IsClub θ C`: C ⊆ θ, unbounded, and each ζ < θ, ζ ≠ 0, that is a limit of elements of C is in C. Right; the same clauses as in `clubSets`. "ζ ≠ 0" only removes the empty case.
- `LimitAgreeClub`: "the element of the well-order θ with α elements below it" is `typein (<) a = α` in Lean: the elements below a have **order type** α. That is the usual meaning of "place α"; read as a number of elements it would be wrong. For each α < θ there is such an a (checked), so "for all a" is not empty. All structures of both iterations are assumed to be well-founded.
- κ < δ is written only in `LimitIteratesExist`. In the others it follows from K ∈ L_δ[V].
- `LimitIteratesExist` is for all linear orders. For orders that are not well-orders this says little (ROADMAP-DETAILS says so elsewhere).
- `LimitIteratesWellFounded` assumes that V is normal for all sets and functions. No other statement gives well-foundedness.

**`cert_unif`** [read]. For a formula f with code in L_a[V] there is one level b < δ that has, for every E ∈ L_a[V], the set A of all assignments and a partial truth relation S for the subformulas of f. An assignment is a set of pairs (i, x), and all of them lie in L_{a+3}[V], whatever f is. So nothing grows with f, and this is why κ + ω is enough. S is cut out of one box by one formula with bounded levels (`Loc.cut`), and b does not depend on E or f. Conditions, both met where it is used: the code of f is in L_a[V], and one b for all formulas needs a > ω (`crt_unif` has ω < δ; it holds since κ > ω, `omega_lt`). `crt_at` gives, at each limit, a certificate for one y, with b depending on y. Certificates may carry any marks; `crt_sound` holds for all of them.

**`exists_Y`** [read]. Induction on d: {L_β[V] : β < d} ∈ L_δ[V] for each limit δ > d. Zero and successors are immediate. For a limit d the set is cut out of L_d[V] by "z is in some Y ∈ L_d[V] that is a correct list with certificates in L_d[V]". One inclusion uses `crt_sound`, `crt_at` at δ := d; the other uses the induction hypothesis at the limit d. No circle and no gap.

**`Base`, `Tru`, `Cert`, `Img`, names in `Choice`** [read]. `exists_src` and `choice_ae` take a name (a formula code and a finite set of ordinals ≤ d) and truth over L_e[V] with certificates below δ. No error found. `length_add` (δ = κ + ω gives δ' = κ' + ω) [read]: right; it uses that the map is cofinal and keeps x + n.

**`succ_no_ultrapower`** [read]: right, for any V, also not normal.

## B. mover-maps

- `mmp_rep` [read]: the three parts are as described. (1) The copies are exactly the finite closed sets with k partial maps, each contained in a mover. (2) Equal patterns = isomorphic with the maps. (3) Every pattern has a copy in each α ≥ ω^ω.
- `mmp_expand` [read]: copies of P = copies of P without maps. The pattern itself contains the test that each named map belongs to a mover, and this test can be read from the points.
- `words_order` [read]: for any partial maps R the order of the points one gets by applying the functions `act` (the least movers) to the points is the same in any two copies, also in different worlds.
- `nam_not_agree`: see 1 above. `nam_not_passes` follows and is right.
- `stage_points` [read]: for a well-founded stage M_α the iterate of M_α along β is isomorphic to M_{α+β}, and its critical point j goes to the one at α + j. Hypotheses: ω·δ = δ, V normal at δ. With `Ale.stage_add` it should hold for all limits δ [hand, not written].
- `min_program`: right with the words "for maps that must belong to movers" (`noMaps`: no forbidden maps). It holds in every world. The function is computable by a search that stops; no bound is shown, as the lane says.

## C. agree-gap

- `disagree_at_plus` is as described: V a normal measure on κ for all sets and functions, μ = κ⁺ of L[V] of cofinality ω. Then some small level of length exactly μ differs from V at a set y in both levels, y ∈ V', y ∉ V, and μ < κ⁺ of L[V'].
- `cut_exact`: if L_d[W] is a small level that differs from V, d ≥ μ, then L_μ[W] is a small level, with the same W, and differs from V at some set in both. The set can be another one, and it can lie in W or in V. It is a theorem about the inner definitions only; there is no plain statement of it.
- `good_ae` [read]: each p ∈ L_m[V] is a good node at almost all ξ. It uses that U itself, not only its trace in L[V], is closed under countable intersections, for the descending sequence of ranks. That is covered by the hypothesis.
- `split_ae` [read]: the diagonal set S is in L[V], since goodness is definable there; both answers to "S ∈ V?" fail.
- `small_of`, with `node_fun`, `small_col`, `wf_fam` [read]: from p a sequence of good nodes, each part contained in the next. The ordinals below κ definable from the union are below ξ, because finitely many parameters lie in one part. The collapse has length < ξ⁺ by counting, critical point ξ, and well-founded iterates since it maps into one level L_m[V] and U is closed under countable intersections. The functions u_k put the order of R_k below ξ into the collapse. `node_fun` uses that R_k is well-founded in the real universe and the alternative in L_m[V] "ranked, or a set without a least element"; both cases are treated. No gap found.
- The rules for definable relations (`Ev`, `Tm`: right at all limits above some bound) [read]: sound; bounded quantifiers use that the values are in the level.
- The sentences in ROADMAP, ROADMAP-DETAILS and EXPOSITION on this lane are right.

## Corrections

Each old text occurs exactly once in its file (`scratch/count.py`). After them the grade "not audited" is gone where the statements were read here.

**ROADMAP.md**

1. Old: [Lean, plain statements read by the main thread, not audited, N:all-lengths; for ω·δ = δ second reader N:audit-movers]
   New: [Lean, second reader N:audit-late, N:all-lengths]
2. Old: | yes, `mmp_passes` [Lean, not audited] | representation theorem `mmp_rep` [Lean, not audited]. But the maps carry no information of their own (`mmp_expand`); whether the level counts is a question to the user |
   New: | yes, `mmp_passes` [Lean, second reader N:audit-late] | representation theorem `mmp_rep` [Lean, second reader]. But the named maps are only labels: they add no condition on the copies (`mmp_expand`); whether the level counts is a question to the user |
3. Old: whether a level counts as one with moving maps if its patterns contain the maps but the maps carry no information of their own (`mmp`,
   New: whether a level counts as one with moving maps if its patterns name maps, but the copies are the same with and without the names (`mmp`,
4. Old: Proved for all limits δ (stage 3), with stages of stages and agreement at a club of stages; table in N:all-lengths.
   New: Proved for all limits δ (stage 3) if the iterates are well-founded, with stages of stages and agreement at a club of stages [Lean, second reader N:audit-late]; table in N:all-lengths.
5. Old: (`disagree_at_plus`) [Lean, not audited, N:agree-gap]
   New: (`disagree_at_plus`) [Lean, second reader N:audit-late, N:agree-gap]

**ROADMAP-DETAILS.md**

6. Old: **It is a definitional expansion of `mrp` (`mmp_expand`), so the maps carry no information of their own:** the pattern decides
   New: **It is a definitional expansion of `mrp`: the named maps add no condition on the copies (`mmp_expand`).** Which maps are named is a label. The points of the pattern decide
7. Old: if the mover itself belongs to the world and is named, worlds with different movers do not agree (`nam_not_agree`). Along the iterates of one measure the patterns see only the order of the indices (`iter_copy`), and the iterate of a stage gives the same patterns (`stage_points`, `stage_copy`).
   New: if the mover itself belongs to the world and is named, not all worlds agree (`nam_not_agree`, two movers on ω + 2). Along the iterates of one L_δ[V], V normal at δ and ω·δ = δ, the patterns see only the order of the indices (`iter_copy`), and the iterate of a well-founded stage gives the same patterns (`stage_points`, `stage_copy`).
8. Old: whether decision 7 accepts a level in which the maps carry no information of their own [Lean, not audited; `lanes/main/agents-2026-12-23/mover-maps/NOTE.md`].
   New: whether decision 7 accepts a level in which the copies are the same with and without the named maps [Lean, second reader: `lanes/main/agents-2026-12-23/audit-late/NOTE.md`; `lanes/main/agents-2026-12-23/mover-maps/NOTE.md`].
9. Two grades.
   Old: [Lean, statements read by the main thread, not audited; `lanes/main/agents-2026-12-23/agree-gap/NOTE.md`]
   New: [Lean, second reader: `lanes/main/agents-2026-12-23/audit-late/NOTE.md`; `lanes/main/agents-2026-12-23/agree-gap/NOTE.md`]
   Old: [Lean, plain statements read by the main thread, not audited; `lanes/main/agents-2026-12-23/all-lengths/NOTE.md`]
   New: [Lean, second reader: `lanes/main/agents-2026-12-23/audit-late/NOTE.md`; `lanes/main/agents-2026-12-23/all-lengths/NOTE.md`]

**lanes/main/stage-3/EXPOSITION.md** (the new names have to be added to the list of names printed for the page)

10. Old: The first theorem in each of these three points holds for all δ > κ with ω·δ = δ [`Cld.ultrapower_level`†, `Cld.ultrapower_theta`†, `Cld.compare_theta`†].
    New: The first theorem in each of these four points holds for every limit δ > κ, for example κ + ω [`limit_iterates_exist`, `limit_ultrapower_level`, `limit_ultrapower_theta`, `limit_compare_theta`]. Moreover, if all stages of two iterations of length θ are well-founded, their measures agree on the common sets at the stages in a closed unbounded set [`limit_agree_club`].
11. Old: limits δ with ω·δ ≠ δ;
    New: collapses, and two critical points, for limits δ with ω·δ ≠ δ;
12. Old: some small level of length μ disagrees with U [`disagree_at_plus`†]
    New: some small level of length μ disagrees with U [`disagree_at_plus`]

**lanes/main/stage-3/STATE.md** (not asked for, same outdated point)

13. Old: - Limits δ with ω·δ ≠ δ;
    New: - Collapses, and two critical points, for limits δ with ω·δ ≠ δ;

**Notes and comments of the lanes** (for their authors; nothing was changed): all-lengths NOTE, "special cases now" (3), "no ultrapower at all" (5), "L_{d+2}[V]" (9); comment on `ClosedUltrapowerLevel` in `PlainAle` (4); heading at the end of `PlainAleProof` (3); mover-maps NOTE and `BenchMmpMap`, "worlds with different movers" (1).
