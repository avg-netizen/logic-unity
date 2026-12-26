-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeOwnerCompositionLayout; 135 of 154 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotConeOwnerCompositionRename

/-! # DotConeOwnerCompositionLayout

9 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeOwnerComposition:
`Layout`, `rename_move`.
-/

namespace LogicUnity.CrossRepo.DotConeOwnerComposition

open LogicUnity.Lanes.AstraA3 (Zone)

open DotConeForest (Term Cap Items)

structure Layout (fs gs : List Cap) (f : ℕ → ℕ) : Prop where
  inside : ∀ i, i < fs.length → f i < gs.length
  monotone : ∀ i j, i < j → j < fs.length → f i < f j
  tail : ∀ i, fs.length ≤ i → f i=gs.length+(i-fs.length)
  cap : ∀ (i : ℕ) (h : i < fs.length),
    gs[f i]'(inside i h) =
      ⟨(fs[i]'h).form.map f, rename (fs[i]'h).list (rebase i (f i) f)⟩

theorem Layout.end_index {fs gs f} (P : Layout fs gs f) : f fs.length=gs.length := by
  simpa using P.tail _ le_rfl

theorem Layout.full_rebase {fs gs f} (P : Layout fs gs f) :
    rebase fs.length gs.length f=f := by
  funext i
  by_cases h : i < fs.length
  · exact rebase_below h
  · exact (rebase_above (not_lt.mp h)).trans (P.tail i (not_lt.mp h)).symm

theorem Layout.append {fs gs f} (P : Layout fs gs f) (o : DotConeForest.Form) (a : Items) :
    Layout (fs++[(⟨o,a⟩ : Cap)]) (gs++[(⟨o.map f,rename a f⟩ : Cap)]) f := by
  have t : (fs++[(⟨o,a⟩ : Cap)]).length=fs.length+1 := by simp
  have u : (gs++[(⟨o.map f,rename a f⟩ : Cap)]).length=gs.length+1 := by simp
  have inside : ∀ i, i < (fs++[(⟨o,a⟩ : Cap)]).length → f i < (gs++[(⟨o.map f,rename a f⟩ : Cap)]).length := by
    intro i hi
    rw [t] at hi
    rw [u]
    rcases Nat.lt_succ_iff.mp hi |>.lt_or_eq with lt|rfl
    · exact (P.inside _ lt).trans (Nat.lt_succ_self _)
    · exact P.end_index.symm ▸ Nat.lt_succ_self _
  refine ⟨inside,?_,?_,?_⟩
  · intro i j ij hj
    rw [t] at hj
    rcases Nat.lt_succ_iff.mp hj |>.lt_or_eq with lt|rfl
    · exact P.monotone _ _ ij lt
    · exact P.end_index.symm ▸ P.inside _ ij
  · intro i hi
    rw [t] at hi ⊢
    rw [u,P.tail _ (by omega)]
    omega
  · intro i hi
    have h := hi
    rw [t] at h
    rcases Nat.lt_succ_iff.mp h |>.lt_or_eq with lt|rfl
    · rw [List.getElem_append_left (P.inside _ lt),List.getElem_append_left lt]
      exact P.cap i lt
    · simp only [P.end_index,List.getElem_append_right (Nat.le_refl _),
        Nat.sub_self,List.getElem_cons_zero,P.full_rebase]

theorem Layout.capture_at {fs gs f} (P : Layout fs gs f) {i : ℕ}
    (hi : i < fs.length) :
    rename ((fs[i]'hi).list.lift i (fs.length-i)) f =
      (gs[f i]'(P.inside i hi)).list.lift (f i) (gs.length-f i) := by
  rw [P.cap i hi]
  exact capture_shift _ hi.le (P.inside _ hi).le
    (fun j hj => P.monotone _ _ hj hi) P.tail

theorem Layout.next_lift {fs gs f} (P : Layout fs gs f) (a : Term z) :
    rename (a.lift fs.length 1) f=(rename a f).lift gs.length 1 := by
  rw [←rename_insertAt,←rename_insertAt,rename_comp,rename_comp]
  apply rename_congr
  intro i
  by_cases h : i < fs.length
  · simp [Function.comp_apply,insertAt,h,P.inside _ h]
  · have a : fs.length ≤ i := not_lt.mp h
    have b : fs.length ≤ i+1 := by omega
    rw [Function.comp_apply,Function.comp_apply,insertAt,if_neg h,P.tail _ b]
    have e := P.tail _ a
    unfold insertAt
    rw [e,if_neg (by omega)]
    omega

theorem Layout.last_cap {fs gs : List Cap} {F G : Cap} {f : ℕ→ℕ}
    (P : Layout (fs++[F]) (gs++[G]) f)
    (last : f ((fs++[F]).length-1)=(gs++[G]).length-1) :
    f fs.length=gs.length ∧
      G.form=F.form.map f ∧
      rename (F.list.lift fs.length 1) f=G.list.lift gs.length 1 := by
  have e := last
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at e
  have hc := P.cap fs.length (by simp)
  have eq : G=⟨F.form.map f,rename F.list (rebase fs.length gs.length f)⟩ := by
    simpa [e] using hc
  have w := P.capture_at (i:=fs.length) (by simp)
  have w' : rename (F.list.lift fs.length 1) f=G.list.lift gs.length 1 := by
    simpa [e] using w
  exact ⟨e,congrArg Cap.form eq,w'⟩

theorem Layout.gs_ne_nil {fs gs : List Cap} {F : Cap} {f : ℕ→ℕ}
    (P : Layout (fs++[F]) gs f) : gs≠[] := by
  intro e
  have h := P.inside 0 (by simp)
  simp [e] at h

theorem rename_move {z : Zone} {fs own} {a b : Term z} (h : Term.Move fs own a b)
    {gs f} (P : Layout fs gs f)
    (last : z = .forest ∨ z = .body → f (fs.length-1)=gs.length-1) :
    Term.Move gs (own.map f) (rename a f) (rename b f) := by
  induction h generalizing gs f with
  | node m ih => exact .node (ih P (fun e => (Term.under_inner _ e).elim))
  | req m ih => exact .req (ih P (by simp))
  | unit m ih =>
    apply Term.Move.unit
    exact ih (P.append ..) (fun _ => by simpa using P.end_index)
  | mark m ih => exact .mark (ih P (fun _ => last (.inl rfl)))
  | deep m ih =>
    apply Term.Move.deep
    have w := ih P (by simp)
    simpa [last (.inr rfl)] using w
  | @unit0 fs own i =>
    rw [rename_X]
    exact .unit0
  | @mark0 fs F own l =>
    cases gs using List.reverseRecOn with
    | nil => exact (P.gs_ne_nil rfl).elim
    | append_singleton gs G =>
      obtain ⟨_,e₁,e₂⟩ := P.last_cap (last (.inl rfl))
      rw [rename_X,←e₁,e₂]
      exact .mark0
  | @copy fs F own b =>
    cases gs using List.reverseRecOn with
    | nil => exact (P.gs_ne_nil rfl).elim
    | append_singleton gs G =>
      obtain ⟨_,e₁,e₂⟩ := P.last_cap (last (.inr rfl))
      rw [rename_X,←e₁,e₂]
      exact .copy
  | @reqLeaf _ fs own c i h =>
    have key : (gs[f c]'(P.inside c h)).form=(fs[c]'h).form.map f :=
      congrArg Cap.form (P.cap c h)
    rw [rename_X,P.capture_at h,← key]
    exact .reqLeaf (P.inside c h)
  | @om fs own i =>
    simp only [rename,rename_X,P.next_lift]
    exact .om
  | @kf fs F own =>
    cases gs using List.reverseRecOn with
    | nil => exact (P.gs_ne_nil rfl).elim
    | append_singleton gs G =>
      obtain ⟨_,e₁,e₂⟩ := P.last_cap (last (.inl rfl))
      simp only [rename,rename_X,←e₁,e₂]
      exact .kf
  | donors n =>
    simp only [rename,rename_pending]
    exact .donors n

end LogicUnity.CrossRepo.DotConeOwnerComposition
