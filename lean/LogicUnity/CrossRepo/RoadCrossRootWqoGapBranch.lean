import LogicUnity.CrossRepo.RoadCrossRootWqoGapNest
/-!
# Embeddings that keep branches apart, for finite labels

`Tn`: finite ordered forests with a label in `ℕ` at each edge. `Gs`: the rules of an embedding with gap condition that sends different trees of a forest into different trees; so different children of a row go above different children of its image.
* **`gs_wq`**: `Gs` is a well-quasi-order.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGap
/-- Finite ordered forests with labels in `ℕ` at the edges. -/
inductive Tn : Type
  | nil : Tn
  | cons (l : ℕ) (t r : Tn) : Tn
/-- `nil`; a tree is passed over; a tree goes root to root to a tree; a tree goes deeper into a tree, along a path with labels of at least its own. -/
inductive Gs : Tn → Tn → Prop
  | nil (G : Tn) : Gs .nil G
  | skip {F r : Tn} (l : ℕ) (t : Tn) : Gs F r → Gs F (.cons l t r)
  | mat {l l' : ℕ} {t t' r r' : Tn} : l ≤ l' → Gs t t' → Gs r r' → Gs (.cons l t r) (.cons l' t' r')
  | deep {l l' : ℕ} {t t' r r' : Tn} : l ≤ l' → Gs (.cons l t .nil) t' → Gs r r' → Gs (.cons l t r) (.cons l' t' r')
def tnL : Tn → List (Item Tn Empty)
  | .nil => []
  | .cons l t r => .inr (l,t) :: tnL r
def tnSz : Tn → ℕ
  | .nil => 0
  | .cons _ t r => tnSz t+tnSz r+1
theorem list_hole {A : Type} : ∀ l : List A, its (.list .hole) l = l
  | [] => rfl
  | x :: l => congrArg (x :: ·) (list_hole l)
theorem gs_mem {l : ℕ} {a : Tn} {l' : ℕ} {b : Tn} (h : l ≤ l') (q : Gs a b ∨ Gs (.cons l a .nil) b) : ∀ F, .inr (l',b) ∈ tnL F → Gs (.cons l a .nil) F
  | .cons k t r,m => by
    rcases List.mem_cons.mp m with e|m
    · cases e; exact q.elim (fun q => .mat h q (.nil _)) fun q => .deep h q (.nil _)
    · exact .skip _ _ (gs_mem h q r m)
/-- **The gap theorem for finite ordered trees with labels in `ℕ` and embeddings that keep branches apart.** -/
theorem gs_wq : Wq Gs := by
  refine nest (R:=Empty) (rR:=fun _ _ => True) (P:=Set.univ) (good_list good_hole) (fun f _ => (f 0).elim) Tn tnL tnSz Gs ⟨?_,fun _ _ _ => trivial,?_⟩
  · intro a l b m
    rw [list_hole] at m
    induction a with
    | nil => cases m
    | cons k t r _ ih =>
      rcases List.mem_cons.mp m with m|m
      · cases m; simp only [tnSz]; omega
      · have := ih m; simp only [tnSz]; omega
  · intro a b q
    have one : ∀ x y, IR (.list .hole) (fun _ _ => True) tnL Gs x y → ∀ l a l' b, x = .inr (l,a) → y = .inr (l',b) → l ≤ l' ∧ (Gs a b ∨ Gs (.cons l a .nil) b) := by
      intro x y h
      induction h with
      | leaf => intro _ _ _ _ h; cases h
      | edge p q => intro _ _ _ _ h h'; cases h; cases h'; exact ⟨p,.inl q⟩
      | @deep x z l' b m o _ ih =>
        intro l a k c h h'
        cases h; cases h'
        rw [list_hole] at m
        rcases z with z|⟨k,c⟩
        · exact z.elim
        · have := ih _ _ _ _ rfl rfl
          exact ⟨o,.inr (gs_mem this.1 this.2 _ m)⟩
    replace q : List.SublistForall₂ (IR (.list .hole) (fun _ _ => True) tnL Gs) (tnL a) (tnL b) := q
    generalize hx : tnL a = x, hy : tnL b = y at q
    induction q generalizing a b with
    | nil => cases a with
      | nil => exact .nil _
      | cons => cases hx
    | cons q _ ih =>
      cases a with
      | nil => cases hx
      | cons l t r =>
      cases b with
      | nil => cases hy
      | cons l' t' r' =>
      cases hx; cases hy
      obtain ⟨h,q|q⟩ := one _ _ q _ _ _ _ rfl rfl
      · exact .mat h q (ih _ _ rfl rfl)
      · exact .deep h q (ih _ _ rfl rfl)
    | cons_right _ ih =>
      cases b with
      | nil => cases hy
      | cons l' t' r' => cases hy; exact .skip _ _ (ih _ _ hx rfl)
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGap

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.gs_wq
