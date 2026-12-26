-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCoreConverse313; 179 of 205 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.RnSignedCovering313

/-! # RnCoreConverse313

9 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCoreConverse313:
`O`, `ExactOn`, `support`, `Block`, `downward`, `Earlier`, `ExactOn.signed`, `first_column`.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnCoreConverse313

open Alexander313.Carlson

open Alexander313.Wilken

abbrev O := Ordinal.{0}

def ExactOn (F : Finset O) (f : O → O) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, (f x < f y ↔ x < y) ∧ (R1 (f x) (f y) ↔ R1 x y) ∧
    (R2 (f x) (f y) ↔ R2 x y)

theorem support (F : Finset O) (h : ∀ x ∈ F, x < coreBound) :
    ∃ U : Finset O, F ⊆ U ∧ IsominimalOrdinalSet U := by
  classical
  have ex : ∀ x : O, ∃ U : Finset O, x ∈ F → x ∈ U ∧ IsominimalOrdinalSet U := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨U,u⟩ := (isominimal_core_iff_lt x).mpr (h x hx)
      exact ⟨U,fun _ => u⟩
    · exact ⟨∅,fun e => (hx e).elim⟩
  choose U hU using ex
  exact ⟨F.biUnion U,fun x hx => Finset.mem_biUnion.mpr ⟨x,hx,(hU x hx).1⟩,
    IsominimalOrdinalSet.biUnion F U fun x hx => (hU x hx).2⟩

variable {a b : O} {U : Finset O}

/-- A reflected block with the endpoint information retained. -/
structure Block (k : Lvl) (U : Finset O) (a b : O) (f : O → O) : Prop where
  low : ∀ x ∈ U, x < b → f x < a
  fixed : ∀ x ∈ U, x < a → f x = x
  exactOn : ExactOn (U.filter (· < b)) f
  link : ∀ x ∈ U, a ≤ x → x < b → (R1 (f x) a ↔ k = .two ∧ R1 x b)
  cross : ∀ x ∈ U, a ≤ x → x < b → ∀ y ∈ U, a ≤ y →
    (R1 (f x) y → R1 a y) ∧ ¬ R2 (f x) y
  minimal : IsominimalOrdinalSet (U ∪ (U.filter (· < b)).image f)

theorem downward {k : Lvl} (hu : IsominimalOrdinalSet U) (ha : a ∈ U) (hb : b ∈ U)
    (lt : a < b) (r : (Str.ofOrdinals U).rel k a b) :
    ∃ f, Block k U a b f := by
  classical
  let L := ordinalRationalRelabeling U
  let P := (Str.ofOrdinals U).map L.toFun
  have e : Str.IsIso (Str.ofOrdinals U) P L.toFun :=
    L.isIso (P := Str.ofOrdinals U) (Finset.Subset.refl U)
  have ep := e.isPattern (Str.ofOrdinals_isPattern U)
  let X := U.filter (fun x => a ≤ x ∧ x < b)
  have hx : ∀ z ∈ X.image L.toFun, z ∈ P.U ∧ L.toFun a ≤ z ∧ z < L.toFun b := by
    intro z hz
    obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp h
    exact ⟨e.mem h1,(e.le_iff ha h1).mpr h2,(e.lt_iff h1 hb).mpr h3⟩
  obtain ⟨N,g,D⟩ := Str.DownData.exists_rat ep (e.mem ha) (e.mem hb) ((e.lt_iff ha hb).mpr lt)
    ((e.rel_iff ha hb k).mp r) hx ⟨_,Finset.mem_image_of_mem L.toFun
      (show a ∈ X from Finset.mem_filter.mpr ⟨ha,le_rfl,lt⟩)⟩
  let Q := P.downward k (L.toFun a) (L.toFun b) N g
  let A := PatternRealization.ofPattern P ep
  let B := PatternRealization.ofPattern Q D.isPattern
  have fix (x) (h : x ∈ U) : B.label (L.toFun x) = x := by
    rw [D.cofinallyValid.valid.least_copy_agrees A B _ (e.mem h)]
    exact (A.label_eq_of_isominimal_copy
      (L.inverse_isIso (P := Str.ofOrdinals U) (Finset.Subset.refl U)) hu _ (e.mem h)).trans
        (L.left_inv x h)
  have pre (x) (h : x ∈ X) : ∃ z ∈ N, g z = L.toFun x := by
    apply Finset.mem_image.mp
    rw [D.himage]
    exact Finset.mem_image_of_mem _ h
  let c (x) := if h : x ∈ X then (pre x h).choose else L.toFun x
  have new (x) (h : x ∈ X) : c x ∈ N ∧ g (c x) = L.toFun x := by
    simp only [c,dif_pos h]
    exact (pre x h).choose_spec
  have old (x) (h : x < a) : c x = L.toFun x :=
    dif_neg (fun hx => h.not_ge (Finset.mem_filter.mp hx).2.1)
  let T := U.filter (· < b)
  have get (x) (h : x ∈ T) : c x ∈ Q.U ∧ Str.InLow N P (L.toFun a) (c x) ∧
      Str.back N g (c x) = L.toFun x ∧ c x < L.toFun a := by
    obtain ⟨hx,l⟩ := Finset.mem_filter.mp h
    rcases lt_or_ge x a with l'|l'
    · rw [old x l']
      have t := (e.lt_iff hx ha).mpr l'
      exact ⟨D.isSub.1 (e.mem hx),D.low_of_L (e.mem hx) t,D.back_L (e.mem hx),t⟩
    · obtain ⟨m,v⟩ := new x (Finset.mem_filter.mpr ⟨hx,l',l⟩)
      exact ⟨Finset.mem_union_right _ m,D.low_of_N m,(D.back_N m).trans v,D.hNa _ m⟩
  let f := B.label ∘ c
  have memA := D.isSub.1 (e.mem ha)
  refine ⟨f,?_,?_,?_,?_,?_,?_⟩
  · intro x hx l
    have u := get x (Finset.mem_filter.mpr ⟨hx,l⟩)
    exact (B.seed_isIso.2.1 _ u.1 _ memA u.2.2.2).trans_eq (fix a ha)
  · intro x hx l
    exact (congrArg B.label (old x l)).trans (fix x hx)
  · intro x hx y hy
    obtain ⟨m,u,s,_⟩ := get x hx
    obtain ⟨n,v,t,_⟩ := get y hy
    have ex := (Finset.mem_filter.mp hx).1
    have ey := (Finset.mem_filter.mp hy).1
    have rxy := B.seed_isIso.2.2 _ m _ n
    refine ⟨(B.seed_isIso.lt_iff m n).trans ?_, rxy.1.symm.trans ?_, rxy.2.symm.trans ?_⟩
    · rw [← e.lt_iff ex ey,← s,← t]
      exact ⟨D.low_back_mono u v,fun l => lt_of_not_ge fun w => l.not_ge (D.low_back_le v u w)⟩
    · rw [D.r₁_low u v,s,t]
      exact (e.2.2 x ex y ey).1.symm
    · rw [D.r₂_low u v,s,t]
      exact (e.2.2 x ex y ey).2.symm
  · intro x hx l d
    obtain ⟨m,v⟩ := new x (Finset.mem_filter.mpr ⟨hx,l,d⟩)
    have h := (B.seed_isIso.2.2 _ (show c x ∈ Q.U from Finset.mem_union_right _ m) _ memA).1
    change Q.r₁ _ _ ↔ R1 (f x) (B.label (L.toFun a)) at h
    rw [fix a ha] at h
    rw [← h,D.r₁_NH m (e.mem ha) le_rfl,v]
    exact and_congr Iff.rfl ((and_iff_left (ep.refl₁ _ (e.mem ha))).trans (e.2.2 x hx b hb).1.symm)
  · intro x hx l d y hy ay
    have m := (new x (Finset.mem_filter.mpr ⟨hx,l,d⟩)).1
    have r := B.seed_isIso.2.2 _ (show c x ∈ Q.U from Finset.mem_union_right _ m)
      _ (D.isSub.1 (e.mem hy))
    have t := (e.le_iff ha hy).mpr ay
    have r1 : Q.r₁ (c x) (L.toFun y) ↔ R1 (f x) (B.label (L.toFun y)) := r.1
    have r2 : Q.r₂ (c x) (L.toFun y) ↔ R2 (f x) (B.label (L.toFun y)) := r.2
    rw [fix y hy] at r1 r2
    exact ⟨fun j => (e.2.2 a ha y hy).1.mpr ((D.r₁_NH m (e.mem hy) t).mp (r1.mpr j)).2.2,
      fun j => D.not_r₂_NH m (e.mem hy) t (r2.mpr j)⟩
  · have eq : U ∪ T.image f = Q.U.image B.label := by
      ext z
      constructor
      · intro hz
        rcases Finset.mem_union.mp hz with h|h
        · exact Finset.mem_image.mpr ⟨_,D.isSub.1 (e.mem h),fix z h⟩
        · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
          exact Finset.mem_image.mpr ⟨_,(get x hx).1,rfl⟩
      · intro hz
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
        rcases Finset.mem_union.mp hy with m|m
        · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m
          rw [fix x hx]
          exact Finset.mem_union_left _ hx
        · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (D.g_mem m)
          obtain ⟨u,v⟩ := new x hx
          have w := v.trans he
          have eq' := le_antisymm ((D.g_le_iff u m).mp w.le) ((D.g_le_iff m u).mp w.ge)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.2⟩,
              congrArg B.label eq'⟩)
    rw [eq]
    exact B.image_isominimal

/-- The signed version of Carlson's first clause on its own relations. -/
theorem exact_reflection (hb : b < coreBound) (r : R1 a b)
    (F : Finset O) (hF : ∀ x ∈ F, x < b) :
    ∃ f : O → O, (∀ x ∈ F, f x < a) ∧ (∀ x ∈ F, x < a → f x = x) ∧ ExactOn F f := by
  rcases (R1_le r).lt_or_eq with lt|rfl
  · obtain ⟨U,hU,hu⟩ := support (insert a (insert b F)) (by
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · exact lt.trans hb
      · exact hb
      · exact (hF x hx).trans hb)
    have sub : F ⊆ U := fun _ h => hU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    obtain ⟨f,t⟩ := downward (k := .one) hu (hU (by simp)) (hU (by simp)) lt r
    exact ⟨f,fun x hx => t.low x (sub hx) (hF x hx),fun x hx => t.fixed x (sub hx),
      fun x hx y hy => t.exactOn x (Finset.mem_filter.mpr ⟨sub hx,hF x hx⟩)
        y (Finset.mem_filter.mpr ⟨sub hy,hF y hy⟩)⟩
  · exact ⟨id,hF,fun _ _ _ => rfl,fun _ _ _ _ => ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩⟩

def Earlier (b : O) := ∀ x y : O, y < b →
  (PureRelations.R1 x y ↔ R1 x y) ∧ (PureRelations.R2 x y ↔ R2 x y)

theorem ExactOn.signed {F : Finset O} {f : O → O} (e : ExactOn F f) (h : Earlier b)
    (l : ∀ x ∈ F, x < b) (m : ∀ x ∈ F, f x < b) :
    PureRelations.PreservesPattern F f := by
  refine ⟨?_,fun x hx y hy => (e x hx y hy).1,?_,?_⟩
  · intro x hx y hy
    refine ⟨fun eq => ?_,congrArg f⟩
    exact le_antisymm (le_of_not_gt fun lt => eq.not_gt ((e y hy x hx).1.mpr lt))
      (le_of_not_gt fun lt => eq.not_lt ((e x hx y hy).1.mpr lt))
  · intro x hx y hy
    exact (h _ _ (m y hy)).1.trans ((e x hx y hy).2.1.trans (h _ _ (l y hy)).1.symm)
  · intro x hx y hy
    exact (h _ _ (m y hy)).2.trans ((e x hx y hy).2.2.trans (h _ _ (l y hy)).2.symm)

/-- In a simultaneous induction the first column now needs no converse
hypothesis at the current endpoint. -/
theorem first_column (hb : b < coreBound) (h : Earlier b) (a : O) :
    PureRelations.R1 a b ↔ R1 a b := by
  constructor
  · intro r
    have l := PureRelations.R1_le r
    exact (R1_iff_firstCondition a b).mpr ⟨l,
      (firstCondition_congr_below l (fun x y d => (h x y d).1)
        (fun x y d => (h x y d).2)).mp (RnSignedCovering313.first r)⟩
  · intro r
    apply PureRelations.R1_of_finiteReflection _ _ (R1_le r)
    intro F hF
    obtain ⟨f,lo,fix,e⟩ := exact_reflection hb r F hF
    exact ⟨f,lo,fix,e.signed h hF fun x hx => (lo x hx).trans_le (R1_le r)⟩

end LogicUnity.CrossRepo.RnCoreConverse313

end
