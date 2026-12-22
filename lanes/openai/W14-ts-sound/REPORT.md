# W14 — partial §3.2 closure

[Lean] Created `lean/LogicUnity/CrossRepo/Wilken2021TSFull.lean`, `lean/LogicUnity/CrossRepo/Wilken2021TSFullSplit.lean`, `lean/LogicUnity/CrossRepo/Wilken2021TSFullSound.lean`, and `lanes/openai/W14-ts-sound/REPORT.md`. All three passed `check_lean` individually in dependency order, no warnings/errors or integrity hits on their final checks. First two built with `build_olean: true`; the last used `false` and has only private helpers. No upstream files edited. Used imported interfaces rather than opening earlier Lean source files.

[Lean] Public declarations, namespace `LogicUnity.CrossRepo.Wilken2021`, implicit `t x y : TSOrd`, `s : List TSOrd`:

`Wilken2021TSFull.lean`:
```lean
theorem muEdgeLoc_holds (ht : IsE1 t) : MuEdgeLoc t
theorem lemma_3_26 (q : IsMuCover t x y s) :
    s.Sublist (locList x y) ↔ s.Pairwise (· < ·)
theorem bar_mnf_split (ht : IsE1 t) (p : IsAddPrincipal y) (m : ¬ IsMultPrincipal y)
    (w : t ^ ω < y) (u : y < infOp t) :
    let a := bar (baseΩ t) y
    let b := y / a
    a*b = y ∧ IsAddPrincipal a ∧ t ≤ a ∧ a < y ∧ IsMultPrincipal b ∧
      a = ω ^ (lastSplit (log ω y)).1 ∧ b = ω ^ (lastSplit (log ω y)).2
```
`Wilken2021TSFullSplit.lean`:
```lean
theorem muBase_between (ht : IsE1 t) (ex : IsEps x) (ey : IsEps y) (l : t < x) (d : x < y)
    (u : y < infOp t) : muBase t y = muBase x y
```
[Lean] All four public declarations have `#print axioms` with output:
```
'LogicUnity.CrossRepo.Wilken2021.muEdgeLoc_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.Wilken2021.lemma_3_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.Wilken2021.bar_mnf_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.Wilken2021.muBase_between' depends on axioms: [propext, Classical.choice, Quot.sound]
```
[Lean] The edge proof applies `lemma_2_31` and `loc_gap_lvl` at the first localization entry ≥ x. The split proof treats the unit base directly via `lemma_2_41`, `thetaLim_zero_eq_opow`, and `lemma_2_30`, handling epsilon tails and the predecessor case. `lemma_3_8` required an epsilon lower base; `muBase_between` instead transports `IT` via agreement of positive levels and uses `argD_trans`.

[Lean] `Wilken2021TSFullSound.lean` is unfinished but compiles. Main private result (implicit ordinal and list variables):
```lean
private theorem doInsert (ht : IsE1 t) (p : IsAddPrincipal q) (E : b = ω ^ q)
    (m : IsMultPrincipal b) (u : b < infOp t) (v : ∀ z ∈ r ++ [x], z*b < infOp t)
    (h : Tracking t (r ++ [x])) (ok : Eligible t b q x r) :
    Tracking t (tsInsertRev t b (x :: r.reverse)) ∧ Finish q (tsInsertRev t b (x :: r.reverse))
```
`Eligible` means `(b ≤ x ∧ q ∣ log ω x) ∨ (IsEps x ∧ t < x ∧ r.reverse.headD t < x)`. `Finish q s` means `∃ z w, s.getLast? = some z ∧ IsLastSplit w q (log ω z)`. Helpers include `endDvd`, `refFacts`, `toRef`, `pathFacts`, `splice`, `candidate`. These are private and not individually axiom-printed.

[paper] 3.25 does not explicitly impose increase on the final edge; 3.26 here is the requested strictly increasing version, with converse, not a claim that all covers increase.

[open] Turn limit before `lemma_3_21_full`, `tsBase_mem_TS`, `tsExt_mem_ExtTS`. Single next step: in `Wilken2021TSFullSound.lean` prove the strong induction invariant `Tracking t (tsBase t a) ∧ ∃ z, BoundedEnd a (tsBase t a) z ∧ IsAddPrincipal z ∧ ∀ w q, IsLastSplit w q (log ω a) → ∃ w', IsLastSplit w' q (log ω z)`. For the bar predecessor use `endDvd` on its exponent split to transfer divisibility by the new q to the terminal exponent, giving `Eligible` for `doInsert`. Use `toRef` for 2.1 and W12 `lemma_3_21_2_step` for boundedness. The pairwise/prefix localization statement still needs a list induction via `muEdgeLoc_holds` and `locList_step`.
