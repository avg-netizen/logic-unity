import LogicUnity.CrossRepo.RoadCrossRootWqoECompBudget
/-!
# CROSS-ROOT: `covE` and `covA` agree on the tapes of `OrdA` that are read early

* `parseA_up`: if the reader of `covA` finds a tree with some budget, it finds one with every larger budget.
* `prsE_low`: with a budget up to 3 the reader of `covE` finds nothing that the reader of `covA` has not found with a smaller budget.
* **`agree`**: for two tapes of `OrdA` on which the reader of `covA` ends with budget 3, `covE` and `covA` give the same answer.
* `leaf_two`: this holds for all blocks of `OrdA` (budget 2, `parseBlk_one`), and `agree_blocks` says it for them; `agree_next`: and one step of rule 5 (or a successor step) further.

Not proved: that both agree on all of `OrdA`. From budget 4 on the reader of `covE` can find a word of steps after a block; whether it can do so in `OrdA` before the reader of `covA` ends is open.
The proof of `parseBlk_one` follows that of `parseBlk_complete` in `GeminiCrossRootRowOrderMonotone` (by Gemini), with the budget made explicit.
-/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoE
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
open LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone (ATree parseA parseALeaf parseBlk parseBlkLeaf parseBlkCut covA)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open OutsideFour (OrdE)

/-! ## Larger budgets -/

section
variable {α β γ α' β' γ' : Type} {a : Option α} {a' : Option α'} {b : Option β} {b' : Option β'}
theorem upO {k : Unit → Option α} {k' : Unit → Option α'} (h : a.isSome = true → a'.isSome = true) (e : (k ()).isSome = true → (k' ()).isSome = true) :
    (a.orElse k).isSome = true → (a'.orElse k').isSome = true := by
  cases a with
  | some x => intro _; exact orElse_some' (h rfl)
  | none => intro g; exact orElse_some (e g)
theorem upM {f : α → β} {f' : α' → β'} (h : a.isSome = true → a'.isSome = true) : (a.map f).isSome = true → (a'.map f').isSome = true := by
  rw [Option.isSome_map,Option.isSome_map]; exact h
theorem upI {c : Prop} [Decidable c] (h : a.isSome = true → a'.isSome = true) : (if c then a else none).isSome = true → (if c then a' else none).isSome = true := by
  split
  · exact h
  · exact id
theorem upB {f : α → β → γ} {f' : α' → β' → γ'} (h : a.isSome = true → a'.isSome = true) (e : b.isSome = true → b'.isSome = true) :
    (a.bind fun u => b.map (f u)).isSome = true → (a'.bind fun u => b'.map (f' u)).isSome = true := by
  intro g
  cases a with
  | none => cases g
  | some x =>
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (h rfl)
    rw [hy,Option.bind_some,Option.isSome_map]
    rw [Option.bind_some,Option.isSome_map] at g
    exact e g
theorem upF {f : ℕ → Option α} {f' : ℕ → Option α'} (h : ∀ c, (f c).isSome = true → (f' c).isSome = true) : ∀ n, (firstSome f n).isSome = true → (firstSome f' n).isSome = true
  | 0 => id
  | n+1 => by rw [firstSome,firstSome]; exact upO (upF h n) (h n)
end

theorem valWF_up : ∀ k P, (valWF k P).isSome = true → (valWF (k+1) P).isSome = true
  | 0,_ => fun h => by cases h
  | k+1,P => by
    have ih := valWF_up k
    rw [valWF,valWF]
    refine upI (upO (upO (upO id ?_) (upF (fun c => ?_) _)) ?_)
    · unfold omegaW; exact upI (upM (ih _))
    · unfold sumW; exact upI (upB (ih _) (ih _))
    · unfold backW
      cases childOf P with
      | none => exact id
      | some Q => exact upM (ih Q)
theorem parseBlk_up (k : ℕ) : ∀ m U, (parseBlk k m U).isSome = true → (parseBlk (k+1) m U).isSome = true
  | 0,_ => fun h => by cases h
  | m+1,U => by
    have ih := parseBlk_up k m
    rw [parseBlk,parseBlk]
    refine upO (upO ?_ (upI (upM (ih _)))) (upF (fun i => ?_) _)
    · unfold parseBlkLeaf
      split
      · exact upM (valWF_up k _)
      · exact id
    · unfold parseBlkCut
      split
      swap; · exact id
      intro g
      obtain ⟨t,g⟩ := Option.isSome_iff_exists.mp g
      obtain ⟨u,hu,g⟩ := Option.bind_eq_some_iff.mp g
      obtain ⟨u',hu'⟩ := Option.isSome_iff_exists.mp (ih (U.take i) (by rw [hu]; rfl))
      rw [hu',Option.bind_some]
      exact (upO (upI (upM (ih _))) (upI (upM (ih _)))) (by rw [g]; rfl)
theorem parseA_up : ∀ k P, (parseA k P).isSome = true → (parseA (k+1) P).isSome = true
  | 0,_ => fun h => by cases h
  | k+1,P => by
    have ih := parseA_up k
    rw [parseA,parseA]
    refine upI (upO (upO (upO ?_ ?_) (upF (fun c => ?_) _)) ?_)
    · unfold parseALeaf
      refine upO (upM (valWF_up k P)) ?_
      split
      · exact id
      · exact upI (parseBlk_up k _ _)
    · unfold GeminiCrossRootRowOrderMonotone.omegaA; exact upI (upM (ih _))
    · unfold GeminiCrossRootRowOrderMonotone.sumA; exact upI (upB (ih _) (ih _))
    · unfold GeminiCrossRootRowOrderMonotone.backA
      cases childOf P with
      | none => exact id
      | some Q => exact upM (ih Q)
/-- What is found with some budget is found with every larger one. -/
theorem parseA_ge {k l : ℕ} {P : Pat} (h : (parseA k P).isSome = true) (e : k ≤ l) : (parseA l P).isSome = true := by
  induction l, e using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact parseA_up l P ih

/-! ## The reader of `covE` with small budgets -/

theorem rd_one (U : Pat) : (rd 1).1 U = none := by
  cases h : (rd 1).1 U with
  | none => rfl
  | some t =>
    exfalso
    change rdB (rd 0).1 (rd 0).2 (rdA 0) U = some t at h
    unfold rdB at h
    split at h
    swap; · cases h
    rcases orElse_split h with h|h
    · rcases orElse_split h with h|h
      · split at h
        swap; · cases h
        obtain ⟨a,e,_⟩ := Option.map_eq_some_iff.mp h
        have := rdA_some e; cases this
      · obtain ⟨i,h⟩ := firstSome_some h
        unfold rdCut at h
        split at h
        · cases h
        · cases h
    · obtain ⟨W,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
theorem rd_two {U : Pat} {t : Tr} (h : (rd 2).1 U = some t) : (parseA 1 (stem++U)).isSome = true := by
  change rdB (rd 1).1 (rd 1).2 (rdA 1) U = some t at h
  unfold rdB at h
  split at h
  swap; · cases h
  rcases orElse_split h with h|h
  · rcases orElse_split h with h|h
    · split at h
      swap; · cases h
      obtain ⟨a,e,_⟩ := Option.map_eq_some_iff.mp h
      rw [rdA_some e]; rfl
    · obtain ⟨i,h⟩ := firstSome_some h
      unfold rdCut at h
      split at h
      · cases h
      · rw [rd_one] at h; cases h
  · obtain ⟨W,_,h⟩ := Option.bind_eq_some_iff.mp h
    rw [rd_one] at h; cases h

/-- With a budget up to 3 the reader of `covE` is never ahead. -/
theorem prsE_low : ∀ k, k ≤ 2 → ∀ P, (prsE (k+1) P).isSome = true → (parseA k P).isSome = true
  | 0,_,P => fun h => by rw [prsE_one] at h; cases h
  | k+1,l,P => fun h => by
    have ih := prsE_low k (by omega)
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
    rw [prsE] at h
    split at h
    swap; · cases h
    next v =>
    rcases orElse_split h with h|h
    · rcases orElse_split h with h|h
      · rcases orElse_split h with h|h
        · obtain ⟨a,e,_⟩ := Option.map_eq_some_iff.mp h
          rw [rdA_some e]; rfl
        · unfold overE at h
          split at h
          swap; · cases h
          next e =>
          obtain rfl|rfl : k = 0 ∨ k = 1 := by omega
          · rw [rd_one] at h; cases h
          · have := rd_two h
            rw [← e] at this
            exact parseA_up 1 P this
      · rw [parseA,if_pos v]
        refine orElse_some' (orElse_some' (orElse_some ?_))
        unfold GeminiCrossRootRowOrderMonotone.omegaA
        exact upI (upM (ih _)) (show (omegaE (prsE (k+1)) P).isSome = true by rw [h]; rfl)
    · rw [parseA,if_pos v]
      rcases orElse_split h with h|h
      · refine orElse_some' (orElse_some ?_)
        refine upF (fun c => ?_) _ (show (firstSome (sumE (prsE (k+1)) P) P.length).isSome = true by rw [h]; rfl)
        unfold sumE GeminiCrossRootRowOrderMonotone.sumA
        exact upI (upB (ih _) (ih _))
      · refine orElse_some ?_
        have h : (backE (prsE (k+1)) P).isSome = true := by rw [h]; rfl
        revert h
        unfold backE GeminiCrossRootRowOrderMonotone.backA
        cases childOf P with
        | none => exact id
        | some Q => exact upM (ih Q)

theorem not_before {P : Pat} (p : OrdA P) (h : (parseA 3 P).isSome = true) : ∀ i, i ≤ Nat.find (parseA_ex p) → prsE i P = none := by
  intro i l
  have m := Nat.find_min' (parseA_ex p) h
  rcases i with _|i
  · rfl
  · by_contra c
    have := prsE_low i (by omega) P (Option.isSome_iff_ne_none.mpr c)
    rw [treeA_low p (by omega)] at this; cases this
/-- **`covE` and `covA` are the same for two tapes that are read with budget 3.** -/
theorem agree {P Q : Pat} (p : OrdA P) (q : OrdA Q) (h : (parseA 3 P).isSome = true) (k : (parseA 3 Q).isSome = true) :
    covE P Q (ordA_ordE p) (ordA_ordE q) = covA P Q p q :=
  covE_iff_covA p q (not_before p h) (not_before q k)

/-! ## The blocks are read with budget 2 -/

theorem wide_one {U : Pat} (w : WideT U) (k : ℕ) : (valWF (k+1) (stem++U)).isSome = true := by
  obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (leafW_iff.mpr (.inr ⟨U,rfl,w⟩))
  rw [valWF,if_pos (valid_iff_syntax.mp (leafW_sound e).valid),leafWF_eq,e]; rfl
theorem parseBlkLeaf_one {U : Pat} (h : LeafA U) (k : ℕ) : (parseBlkLeaf (k+1) U).isSome = true := by
  unfold parseBlkLeaf
  split
  · next c =>
    rw [Option.isSome_map]
    refine wide_one ?_ k
    simp only [Bool.or_eq_true] at c
    rcases c with (c|c)|c
    · exact blkM_wide (.tree ((descT_class U).mp c))
    · obtain ⟨x,hx⟩ := asmI_iff.mp c
      exact blkM_wide (.asm hx)
    · exact wideT_rdF.mp c
  · next c =>
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at c
    rcases h with h|h
    · cases h with
      | tree t => have := (descT_class U).mpr t; rw [c.1.1] at this; cases this
      | asm a => have := asmI_iff.mpr ⟨_,a⟩; rw [c.1.2] at this; cases this
      | gap g => obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp g; rw [e]; rfl
      | cone b =>
        cases gapT U with
        | some A => rfl
        | none =>
          have f : U.all formOK = true := List.all_eq_true.mpr ((forall₂_congr fun _ _ => formOK_iff).mpr b.1)
          have g : (endpointQ (tapeFuel (stem ++ U).length) (stem ++ U)).isSome = true := by simpa [stem,base] using pathK.mpr b.2
          dsimp only
          rw [if_pos (Bool.and_eq_true_iff.mpr ⟨f,g⟩)]; rfl
    · have := wideT_rdF.mpr h; rw [c.2] at this; cases this
theorem parseBlk_one {U : Pat} (h : BlkA U) (k : ℕ) : ∀ m, U.length < m → (parseBlk (k+1) m U).isSome = true := by
  have cut : ∀ (p : ℕ) {V W : Pat}, p = 0 ∨ p = 1 → V ≠ [] → W ≠ [] → (∀ m, V.length < m → (parseBlk (k+1) m V).isSome = true) →
      (∀ m, W.length < m → (parseBlk (k+1) m W).isSome = true) → ∀ m, (layer p V W).length < m → (parseBlk (k+1) m (layer p V W)).isSome = true := by
    intro p V W hp hv hw a b m l
    obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
    have vp := List.length_pos_iff.mpr hv
    have wp := List.length_pos_iff.mpr hw
    have ln := Compose.Tm.lay_len p V W
    obtain ⟨e,f⟩ := Compose.Tm.lay_parts p V W
    unfold parseBlk
    refine orElse_some (firstSome_hits (c:=V.length) ?_ (by omega))
    unfold parseBlkCut
    rw [if_pos ⟨vp,by omega⟩,e]
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (a m (by omega))
    rw [hu,Option.bind_some]
    rcases hp with rfl|rfl
    · refine orElse_some' ?_
      rw [if_pos (by rw [f]; exact layer_mul : layer 0 V W = product V (unlayer 0 V.length ((layer 0 V W).drop V.length))),f,Option.isSome_map]
      exact b m (by omega)
    · refine orElse_some ?_
      rw [if_pos (by rw [f]),f,Option.isSome_map]
      exact b m (by omega)
  induction h with
  | leaf h =>
    intro m l
    obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
    unfold parseBlk
    exact orElse_some' (orElse_some' (parseBlkLeaf_one h k))
  | @mul V W _ _ iu iv =>
    rcases eq_or_ne V [] with rfl|hv
    · have e : product [] W = W := by
        simp only [product,liftAt,List.nil_append,List.length_nil]
        exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
      rwa [e]
    rcases eq_or_ne W [] with rfl|hw
    · rwa [show product V [] = V by simp [product,liftAt]]
    rw [← layer_mul]
    exact cut 0 (.inl rfl) hv hw iu iv
  | @pow V W _ _ hv iu iv =>
    rcases eq_or_ne W [] with rfl|hw
    · rwa [Compose.Tm.layer_nil]
    exact cut 1 (.inr rfl) hv hw iu iv
  | @self V _ hv iu =>
    intro m l
    obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
    have e : (Calc.ready V).dropLast = V := by simp [Calc.ready]
    unfold parseBlk
    refine orElse_some' (orElse_some ?_)
    rw [e,if_pos ⟨hv,rfl⟩,Option.isSome_map]
    exact iu m (by simp only [Calc.ready,List.length_append,List.length_singleton] at l; omega)
/-- **A block of `OrdA` over the first three rows is read with budget 2.** -/
theorem leaf_two {U : Pat} (h : BlkA U) (v : Valid (stem++U)) : (parseA 2 (stem++U)).isSome = true := by
  rw [parseA,if_pos (valid_iff_syntax.mp v)]
  refine orElse_some' (orElse_some' (orElse_some' ?_))
  unfold parseALeaf
  refine orElse_some ?_
  split
  · rfl
  · have e : (stem++U).drop 3 = U := rfl
    rw [e,if_pos rfl]
    exact parseBlk_one h 0 _ (Nat.lt_succ_self _)
theorem agree_blocks {U V : Pat} (u : BlkA U) (v : BlkA V) (p : OrdA (stem++U)) (q : OrdA (stem++V)) :
    covE _ _ (ordA_ordE p) (ordA_ordE q) = covA _ _ p q :=
  agree p q (parseA_up _ _ (leaf_two u p.valid)) (parseA_up _ _ (leaf_two v q.valid))
/-- One step further. -/
theorem next_three {P Q : Pat} (v : Valid P) (w : childOf P = some Q) (h : (parseA 2 Q).isSome = true) : (parseA 3 P).isSome = true := by
  rw [parseA,if_pos (valid_iff_syntax.mp v)]
  refine orElse_some ?_
  unfold GeminiCrossRootRowOrderMonotone.backA
  rw [w,Option.bind_some,Option.isSome_map]
  exact h
theorem agree_next {P P' : Pat} {U V : Pat} (u : BlkA U) (v : BlkA V) (hu : childOf P = some (stem++U)) (hv : childOf P' = some (stem++V)) (p : OrdA P) (q : OrdA P')
    (vu : Valid (stem++U)) (vv : Valid (stem++V)) : covE _ _ (ordA_ordE p) (ordA_ordE q) = covA _ _ p q :=
  agree p q (next_three p.valid hu (leaf_two u vu)) (next_three q.valid hv (leaf_two v vv))

end LogicUnity.CrossRepo.RoadCrossRoot.WqoE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.agree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.agree_blocks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.agree_next
