import LogicUnity.Lanes.AstraC4.TwoPlusTwoComponents

/-! Products on three actual leading blocks, numbered in matrix application order. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

/-- A digit moves a column only to a block with equal or larger level.
The block numbered zero is the first one removed by right-to-left application. -/
structure ThreeComponentOrder (I : MatrixInterp 4) {n m l : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin l ↪ Fin 4) where
  level : Fin 4 → Fin 3
  first_iff : ∀ i, level i = 0 ↔ i ∈ Set.range first
  middle_iff : ∀ i, level i = 1 ↔ i ∈ Set.range middle
  last_iff : ∀ i, level i = 2 ↔ i ∈ Set.range last
  zero : ∀ a, IsDigit a → ∀ i j, level i < level j → leading I a i j = 0

/-- `none` denotes a difference and `some` a leading digit. -/
abbrev ThreeBlockFactor := Option {a : Sym // IsDigit a}

abbrev threeBlockAction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Sym → Module.End ℝ V) (s : List ThreeBlockFactor) : Module.End ℝ V :=
  (s.map fun f => f.elim (D .t - D .f) (fun a => D a.val)).prod

private theorem three_block_stage (I : MatrixInterp 4)
    (level : Fin 4 → Fin 3) (hz : ∀ a, IsDigit a → ∀ i j, level i < level j → leading I a i j = 0)
    {n : ℕ} (e : Fin n ↪ Fin 4) (k : Fin 3) (fiber : ∀ i, level i = k ↔ i ∈ Set.range e)
    (s : List ThreeBlockFactor) (x : V4) (active : ∀ i, level i < k → x i = 0) :
    let D := fun a => (leading I a).mulVecLin
    let L := fun a => (componentMinor I e a).mulVecLin
    (∀ i, level i < k → threeBlockAction D s x i = 0) ∧
      componentProject e (threeBlockAction D s x) = threeBlockAction L s (componentProject e x) := by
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
  change (∀ i, level i < k → threeBlockAction D s x i = 0) ∧
    componentProject e (threeBlockAction D s x) = threeBlockAction L s (componentProject e x)
  induction s with
  | nil => exact ⟨active, rfl⟩
  | cons f s ih =>
    let v := threeBlockAction D s x
    rcases ih with ⟨hv, proj⟩
    cases f with
    | some a =>
      exact ⟨(step a.val a.prop v hv).1, ((step a.val a.prop v hv).2).trans
        (congrArg (L a.val) proj)⟩
    | none =>
      obtain ⟨ht, pt⟩ := step .t trivial v hv
      obtain ⟨hf, pf⟩ := step .f trivial v hv
      constructor
      · intro i hi
        exact sub_eq_zero.mpr ((ht i hi).trans (hf i hi).symm)
      · change componentProject e (D .t v - D .f v) = _
        rw [map_sub, pt, pf]
        change L .t (componentProject e v) - L .f (componentProject e v) = _
        rw [show componentProject e v = _ from proj]
        rfl

/-- Three consecutive segments clear the three levels. Each local hypothesis
uses the actual principal minors and only the corresponding segment. -/
theorem three_component_product_zero (I : MatrixInterp 4) {n m l : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin l ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (right center left : List ThreeBlockFactor)
    (hR : ∀ v, threeBlockAction (fun a => (componentMinor I first a).mulVecLin) right v = 0)
    (hC : ∀ v, threeBlockAction (fun a => (componentMinor I middle a).mulVecLin) center v = 0)
    (hL : ∀ v, threeBlockAction (fun a => (componentMinor I last a).mulVecLin) left v = 0)
    (x : V4) :
    threeBlockAction (fun a => (leading I a).mulVecLin) (left ++ center ++ right) x = 0 := by
  let D := fun a => (leading I a).mulVecLin
  have advance {d : ℕ} (e : Fin d ↪ Fin 4) (k : Fin 3)
      (fiber : ∀ i, order.level i = k ↔ i ∈ Set.range e) (s : List ThreeBlockFactor)
      (v : V4) (active : ∀ i, order.level i < k → v i = 0)
      (kill : ∀ y, threeBlockAction (fun a => (componentMinor I e a).mulVecLin) s y = 0) :
      ∀ i, order.level i ≤ k → threeBlockAction D s v i = 0 := by
    obtain ⟨stays, eq⟩ := three_block_stage I order.level order.zero e k fiber s v active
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
  simpa only [D, Pi.zero_apply, threeBlockAction, List.map_append, List.prod_append, Module.End.mul_apply]
    using t i (by omega)

/-- A difference between two digits with equal middle minors acts as a
zero middle segment, even when the digits differ on both other blocks. -/
theorem three_component_middle_digit_difference_zero (I : MatrixInterp 4) {n m l : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin l ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (right left : List ThreeBlockFactor) (a b : Sym) (ha : IsDigit a) (hb : IsDigit b)
    (he : componentMinor I middle a = componentMinor I middle b)
    (hR : ∀ v, threeBlockAction (fun c => (componentMinor I first c).mulVecLin) right v = 0)
    (hL : ∀ v, threeBlockAction (fun c => (componentMinor I last c).mulVecLin) left v = 0)
    (x : V4) :
    let D := fun c => (leading I c).mulVecLin
    threeBlockAction D left ((D a - D b) (threeBlockAction D right x)) = 0 := by
  let D := fun c => (leading I c).mulVecLin
  let v := threeBlockAction D right x
  obtain ⟨_, hv⟩ :=
    three_block_stage I order.level order.zero first 0 order.first_iff right x (by intro i h; omega)
  rw [hR] at hv
  have low : ∀ i, order.level i < 1 → v i = 0 := by
    intro i hi
    obtain ⟨j,rfl⟩ := (order.first_iff i).1 (by omega)
    exact congrFun hv j
  obtain ⟨va,pa⟩ :=
    three_block_stage I order.level order.zero middle 1 order.middle_iff [some ⟨a,ha⟩] v low
  obtain ⟨vb,pb⟩ :=
    three_block_stage I order.level order.zero middle 1 order.middle_iff [some ⟨b,hb⟩] v low
  simp only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Option.elim_some] at va pa vb pb
  have pm : componentProject middle (D a v) = componentProject middle (D b v) := by
    rw [pa, pb, he]
  let u := (D a - D b) v
  have below : ∀ i, order.level i < 2 → u i = 0 := by
    intro i hi
    change D a v i - D b v i = 0
    by_cases hz : order.level i < 1
    · exact sub_eq_zero.mpr ((va i hz).trans (vb i hz).symm)
    · obtain ⟨j,rfl⟩ := (order.middle_iff i).1 (by omega)
      exact sub_eq_zero.mpr (congrFun pm j)
  obtain ⟨stay, eq⟩ := three_block_stage I order.level order.zero last 2 order.last_iff left u below
  rw [hL] at eq
  funext i
  by_cases hl : order.level i < 2
  · exact stay i hl
  · obtain ⟨j,rfl⟩ := (order.last_iff i).1 (by omega)
    exact congrFun eq j

def blockMask (w : List Bool) : List ThreeBlockFactor :=
  w.map fun b => if b then none else some ⟨.f, trivial⟩

theorem blockMask_action {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Sym → Module.End ℝ V) (w : List Bool) :
    threeBlockAction D (blockMask w) = word (D .f) (D .t - D .f) w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact congrArg (D .f * ·) ih
    · exact congrArg ((D .t - D .f) * ·) ih

theorem split_difference_count (w : List Bool) (k l : ℕ) (h : k + l ≤ w.count true) :
    ∃ u v, w = u ++ v ∧ k ≤ u.count true ∧ l ≤ v.count true := by
  induction w generalizing k with
  | nil =>
    simp at h
    exact ⟨[], [], rfl, by simp [h.1], by simp [h.2]⟩
  | cons b w ih =>
    cases k with
    | zero => exact ⟨[], b :: w, rfl, by simp, by simpa using h⟩
    | succ k =>
      cases b with
      | false =>
        obtain ⟨u, v, rfl, hu, hv⟩ := ih (k + 1) (by simpa using h)
        exact ⟨false :: u, v, rfl, by simpa using hu, hv⟩
      | true =>
        obtain ⟨u, v, rfl, hu, hv⟩ := ih k (by simp at h; omega)
        exact ⟨true :: u, v, rfl, by simpa using hu, hv⟩

theorem block_action_append {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Sym → Module.End ℝ V) (s t : List ThreeBlockFactor) :
    threeBlockAction D (s ++ t) = threeBlockAction D s * threeBlockAction D t := by
  simp [threeBlockAction, List.prod_append]

/-- The three local thresholds add, with an arbitrary left pad on the last
block and an arbitrary right pad on the first. -/
theorem three_component_padded_word_zero (I : MatrixInterp 4) {n m l : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin l ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last) (left right : List ThreeBlockFactor)
    (k c t : ℕ)
    (hR : let D := fun a => (componentMinor I first a).mulVecLin
      ∀ x w, k ≤ List.count true w → word (D .f) (D .t - D .f) w (threeBlockAction D right x) = 0)
    (hC : let D := fun a => (componentMinor I middle a).mulVecLin
      ∀ x w, c ≤ List.count true w → word (D .f) (D .t - D .f) w x = 0)
    (hL : let D := fun a => (componentMinor I last a).mulVecLin
      ∀ x w, t ≤ List.count true w → threeBlockAction D left (word (D .f) (D .t - D .f) w x) = 0)
    (x : V4) (w : List Bool) (hw : k + c + t ≤ w.count true) :
    let D := fun a => (leading I a).mulVecLin
    threeBlockAction D left (word (D .f) (leading I .t - leading I .f).mulVecLin w
      (threeBlockAction D right x)) = 0 := by
  obtain ⟨u, tail, rfl, hu, htail⟩ := split_difference_count w t (c + k) (by omega)
  obtain ⟨v, z, rfl, hv, hz⟩ := split_difference_count tail c k htail
  let D := fun a => (leading I a).mulVecLin
  have eqE : (leading I .t - leading I .f).mulVecLin = D .t - D .f := by
    apply LinearMap.ext
    intro x
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) x
  have H := three_component_product_zero I first middle last order
    (blockMask z ++ right) (blockMask v) (left ++ blockMask u)
    (fun y => by simpa only [block_action_append, blockMask_action, Module.End.mul_apply] using hR y z hz)
    (fun y => by simpa only [blockMask_action] using hC y v hv)
    (fun y => by simpa only [block_action_append, blockMask_action, Module.End.mul_apply] using hL y u hu) x
  dsimp only
  rw [eqE]
  simpa only [D, block_action_append, blockMask_action, word_append, Module.End.mul_apply] using H

theorem matching_singleton_word_zero (I : MatrixInterp 4) (e : Fin 1 ↪ Fin 4)
    (agrees : leading I .t (e 0) (e 0) = leading I .f (e 0) (e 0))
    (x : Fin 1 → ℝ) (w : List Bool) (count : 1 ≤ w.count true) :
    word (componentMinor I e .f).mulVecLin
      ((componentMinor I e .t).mulVecLin - (componentMinor I e .f).mulVecLin) w x = 0 := by
  have eq : componentMinor I e .t = componentMinor I e .f := by
    ext i j
    fin_cases i
    fin_cases j
    exact agrees
  rw [eq, sub_self]
  simpa only [Module.End.one_apply] using word_right_pad_zero _ _ (1 : Module.End ℝ (Fin 1 → ℝ))
    (by rw [mul_one, one_mul]) (by rw [zero_mul]) w count x

end
end LogicUnity.Lanes.AstraC4
