import LogicUnity.Lanes.AstraC4.ThreeComponentCore

/-! Componentwise projection and clearance also hold with differences
between arbitrary digit letters, not just between the binary pair. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

abbrev MixedDigitFactor := Sum ThreeBlockFactor ({a : Sym // IsDigit a} × {a : Sym // IsDigit a})

abbrev mixedDigitAction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Sym→Module.End ℝ V) (s : List MixedDigitFactor) : Module.End ℝ V :=
  (s.map fun f=>f.elim (fun b=>b.elim (D .t-D .f) (fun a=>D a.val))
    (fun ab=>D ab.1.val-D ab.2.val)).prod

theorem mixedDigitAction_original {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Sym→Module.End ℝ V) (s : List ThreeBlockFactor) :
    mixedDigitAction D (s.map Sum.inl)=threeBlockAction D s := by
  simp only [mixedDigitAction,threeBlockAction,List.map_map,Function.comp_def,Sum.elim_inl]

theorem mixedDigitAction_append {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Sym→Module.End ℝ V) (l r : List MixedDigitFactor) :
    mixedDigitAction D (l++r)=mixedDigitAction D l*mixedDigitAction D r := by
  simp only [mixedDigitAction,List.map_append,List.prod_append]

private theorem three_mixed_block_stage (I : MatrixInterp 4)
    (level : Fin 4 → Fin 3) (hz : ∀ a, IsDigit a → ∀ i j, level i < level j → leading I a i j = 0)
    {n : ℕ} (e : Fin n ↪ Fin 4) (k : Fin 3) (fiber : ∀ i, level i = k ↔ i ∈ Set.range e)
    (s : List MixedDigitFactor) (x : V4) (active : ∀ i, level i < k → x i = 0) :
    let D := fun a => (leading I a).mulVecLin
    let L := fun a => (componentMinor I e a).mulVecLin
    (∀ i, level i < k → mixedDigitAction D s x i = 0) ∧
      componentProject e (mixedDigitAction D s x) = mixedDigitAction L s (componentProject e x) := by
  let D := fun a => (leading I a).mulVecLin
  let L := fun a => (componentMinor I e a).mulVecLin
  have step (a : Sym) (ha : IsDigit a) (v : V4) (hv : ∀ i, level i < k → v i = 0) :
      (∀ i, level i < k → D a v i = 0) ∧ componentProject e (D a v) = L a (componentProject e v) := by
    constructor
    · intro i hi
      change ∑ j, leading I a i j * v j = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : level j < k
      · rw [hv j hj, mul_zero]
      · rw [hz a ha i j (lt_of_lt_of_le hi (le_of_not_gt hj)), zero_mul]
    · funext i
      change ∑ j, leading I a (e i) j * v j = ∑ j, leading I a (e i) (e j) * v (e j)
      symm
      apply Fintype.sum_of_injective e e.injective
      · intro j hj
        have ne := mt (fiber j).mp hj
        rcases lt_or_gt_of_ne ne with lo | hi
        · rw [hv j lo, mul_zero]
        · have eq := (fiber (e i)).mpr ⟨i, rfl⟩
          rw [hz a ha _ _ (eq ▸ hi : level (e i) < level j), zero_mul]
      · intro j
        rfl
  change (∀ i, level i < k → mixedDigitAction D s x i = 0) ∧
    componentProject e (mixedDigitAction D s x) = mixedDigitAction L s (componentProject e x)
  induction s with
  | nil => exact ⟨active, rfl⟩
  | cons f s ih =>
    let v := mixedDigitAction D s x
    rcases ih with ⟨hv, proj⟩
    have sub {a b : Sym} (da : IsDigit a) (db : IsDigit b) :
        (∀ i, level i < k → (D a-D b) v i=0) ∧
          componentProject e ((D a-D b) v)=(L a-L b) (mixedDigitAction L s (componentProject e x)) := by
      obtain ⟨ht,pt⟩ := step a da v hv
      obtain ⟨hf,pf⟩ := step b db v hv
      constructor
      · intro i hi
        exact sub_eq_zero.mpr ((ht i hi).trans (hf i hi).symm)
      · change componentProject e (D a v-D b v)=_
        rw [map_sub,pt,pf,show componentProject e v=_ from proj]
        rfl
    cases f with
    | inl f=>
      cases f with
      | some a=>
        exact ⟨(step a.val a.prop v hv).1,((step a.val a.prop v hv).2).trans
          (congrArg (L a.val) proj)⟩
      | none=>exact sub trivial trivial
    | inr ab=>exact sub ab.1.prop ab.2.prop

/-- Three consecutive segments clear the three levels. Each local hypothesis
uses the actual principal minors and only the corresponding segment. -/
theorem three_component_mixed_product_zero (I : MatrixInterp 4) {n m l : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin l ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (right center left : List MixedDigitFactor)
    (hR : ∀ v, mixedDigitAction (fun a => (componentMinor I first a).mulVecLin) right v = 0)
    (hC : ∀ v, mixedDigitAction (fun a => (componentMinor I middle a).mulVecLin) center v = 0)
    (hL : ∀ v, mixedDigitAction (fun a => (componentMinor I last a).mulVecLin) left v = 0)
    (x : V4) :
    mixedDigitAction (fun a => (leading I a).mulVecLin) (left ++ center ++ right) x = 0 := by
  let D := fun a => (leading I a).mulVecLin
  have advance {d : ℕ} (e : Fin d ↪ Fin 4) (k : Fin 3)
      (fiber : ∀ i, order.level i = k ↔ i ∈ Set.range e) (s : List MixedDigitFactor)
      (v : V4) (active : ∀ i, order.level i < k → v i = 0)
      (kill : ∀ y, mixedDigitAction (fun a => (componentMinor I e a).mulVecLin) s y = 0) :
      ∀ i, order.level i ≤ k → mixedDigitAction D s v i = 0 := by
    obtain ⟨stays, eq⟩ := three_mixed_block_stage I order.level order.zero e k fiber s v active
    rw [kill] at eq
    intro i hi
    rcases hi.lt_or_eq with h | h
    · exact stays i h
    · obtain ⟨j, rfl⟩ := (fiber i).mp h
      exact congrFun eq j
  have r := advance first 0 order.first_iff right x (by intro i h; omega) hR
  have c := advance middle 1 order.middle_iff center _ (fun i hi => r i (by omega)) hC
  have t := advance last 2 order.last_iff left _ (fun i hi => c i (by omega)) hL
  funext i
  simpa only [D, Pi.zero_apply, mixedDigitAction, List.map_append, List.prod_append, Module.End.mul_apply]
    using t i (by omega)

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.three_component_mixed_product_zero
