import LogicUnity.CrossRepo.RoadCrossRootMainMeasCount

/-!
# What the ultrapower contains: the definition of Mitchell's order by membership

In the textbook definition `W ◁ U` says that `W` is an element of the ultrapower by `U`. A set of subsets of
`Ω` in the ultrapower is the class of a function `D` that gives a set of subsets of the points below `x`, for
each `x`; a subset `A` of `Ω` belongs to it iff `A` cut down to the points below `x` is in `D x` for almost all `x`.
Nothing is asked of `D x`. The library asks for a normal measure at almost every `x`.

* `class_normal_iff`: the class of `D` is a normal measure on `Ω` iff `D x` is one for almost all `x`.
* `mitchell_iff_mem`: so `W ◁ U` iff `W` is the class of some `D`.
-/

namespace LogicUnity.CrossRepo.MainMeas

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell

set_option autoImplicit false

universe u

variable {Ω : Type u} [LinearOrder Ω]

/-- A family of sets is the family of large sets of a normal measure. -/
def IsMeasure {Λ : Type u} [LinearOrder Λ] (D : Set (Set Λ)) : Prop :=
  ∃ N : NormalMeasure Λ, ∀ B, B ∈ N.U ↔ B ∈ D

/-- The conditions on a family of sets that make it a normal measure. -/
theorem isMeasure_of {Λ : Type u} [LinearOrder Λ] {D : Set (Set Λ)}
    (mono : ∀ B C, B ∈ D → B ⊆ C → C ∈ D) (inter : ∀ B C, B ∈ D → C ∈ D → B ∩ C ∈ D)
    (compl : ∀ B, Bᶜ ∉ D ↔ B ∈ D) (tail : ∀ a, Set.Ioi a ∈ D)
    (countable : ∀ H : ℕ → Set Λ, (∀ n, H n ∈ D) → (⋂ n, H n) ∈ D)
    (diag : ∀ H : Λ → Set Λ, (∀ a, H a ∈ D) → {x | ∀ a < x, x ∈ H a} ∈ D) : IsMeasure D := by
  have un : Set.univ ∈ D := by
    by_contra h
    refine h (mono ∅ _ ((compl ∅).mp ?_) (Set.empty_subset _))
    rwa [Set.compl_empty]
  let F : Filter Λ := ⟨D, un, fun h k => mono _ _ h k, fun h k => inter _ _ h k⟩
  exact ⟨⟨Ultrafilter.ofComplNotMemIff F compl, tail, countable, diag⟩, fun _ => Iff.rfl⟩

/-- The sets that belong to the class of `D` in the ultrapower by `U`. -/
def classOf (U : NormalMeasure Ω) (D : ∀ x : Ω, Set (Set (Set.Iio x))) : Set (Set Ω) :=
  {A | {x | restrictTo A x ∈ D x} ∈ U.U}

/-- If at almost all points some set has a property, one set `A` has it at almost all points. -/
theorem reflect_set (U : NormalMeasure Ω) (Q : ∀ x : Ω, Set (Set.Iio x) → Prop)
    (h : {x | ∃ B, Q x B} ∈ U.U) : ∃ A : Set Ω, {x | Q x (restrictTo A x)} ∈ U.U := by
  classical
  obtain ⟨A, hA⟩ := set_of_family U fun x => if k : ∃ B, Q x B then k.choose else ∅
  refine ⟨A, Filter.mem_of_superset (Filter.inter_mem h hA) ?_⟩
  rintro x ⟨k, e⟩
  have e' : restrictTo A x = _ := e
  have k' : ∃ B, Q x B := k
  rw [dif_pos k'] at e'
  change Q x (restrictTo A x)
  rw [e']
  exact k'.choose_spec

/-- A property of all sets holds at almost all points if each single set has it at almost all points. -/
theorem ae_all_sets (U : NormalMeasure Ω) (Q : ∀ x : Ω, Set (Set.Iio x) → Prop)
    (h : ∀ A : Set Ω, {x | Q x (restrictTo A x)} ∈ U.U) : {x | ∀ B, Q x B} ∈ U.U := by
  by_contra no
  obtain ⟨A, hA⟩ := reflect_set U (fun x B => ¬ Q x B)
    (Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr no) fun x hx => not_forall.mp hx)
  obtain ⟨x, a, b⟩ := U.U.nonempty_of_mem (Filter.inter_mem hA (h A))
  exact a b

theorem ae_imp {U : NormalMeasure Ω} {P Q : Ω → Prop} (h : {x | P x} ∈ U.U → {x | Q x} ∈ U.U) :
    {x | P x → Q x} ∈ U.U := by
  by_cases p : {x | P x} ∈ U.U
  · exact Filter.mem_of_superset (h p) fun x hx _ => hx
  · exact Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr p) fun x hx k => absurd k hx

/-- Families of sets inside the segments, indexed by the points below `x`, come from one family. -/
theorem family_of_families (U : NormalMeasure Ω) (H : ∀ x : Ω, Set.Iio x → Set (Set.Iio x)) :
    ∃ K : Ω → Set Ω, {x | ∀ a : Set.Iio x, restrictTo (K a) x = H x a} ∈ U.U := by
  classical
  choose K hK using fun a : Ω => set_of_family U fun x => if h : a < x then H x ⟨a, h⟩ else ∅
  refine ⟨K, Filter.mem_of_superset (U.diag _ hK) fun x hx a => ?_⟩
  have := hx a.1 a.2
  simp only [Set.mem_setOf_eq] at this
  rwa [dif_pos (show a.1 < x from a.2)] at this

/-- **The class of `D` is a normal measure on `Ω` iff almost every `D x` is a normal measure.** -/
theorem class_normal_iff (U : NormalMeasure Ω) (D : ∀ x : Ω, Set (Set (Set.Iio x))) :
    IsMeasure (classOf U D) ↔ {x | IsMeasure (D x)} ∈ U.U := by
  constructor
  · rintro ⟨W, hW⟩
    have cl : ∀ {A}, A ∈ W.U ↔ {x | restrictTo A x ∈ D x} ∈ U.U := fun {A} => hW A
    have mono : {x | ∀ B C, B ∈ D x → B ⊆ C → C ∈ D x} ∈ U.U := by
      refine ae_all_sets U _ fun A => ae_all_sets U _ fun A' => ae_imp fun h => ?_
      by_cases s : {x | restrictTo A x ⊆ restrictTo A' x} ∈ U.U
      · have : A ⊆ A' := by
          intro a ha
          obtain ⟨x, k, ax⟩ := U.U.nonempty_of_mem (Filter.inter_mem s (U.tail a))
          exact k (show (⟨a, ax⟩ : Set.Iio x) ∈ restrictTo A x from ha)
        exact Filter.mem_of_superset (cl.mp (Filter.mem_of_superset (cl.mpr h) this)) fun x hx _ => hx
      · exact Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr s)
          fun x hx k => absurd k hx
    have inter : {x | ∀ B C, B ∈ D x → C ∈ D x → B ∩ C ∈ D x} ∈ U.U :=
      ae_all_sets U _ fun A => ae_all_sets U _ fun A' => ae_imp fun h => ae_imp fun k =>
        cl.mp (Filter.inter_mem (cl.mpr h) (cl.mpr k))
    have compl : {x | ∀ B, Bᶜ ∉ D x ↔ B ∈ D x} ∈ U.U := by
      refine ae_all_sets U _ fun A => ?_
      by_cases h : A ∈ W.U
      · refine Filter.mem_of_superset (Filter.inter_mem (cl.mp h) (Ultrafilter.compl_mem_iff_notMem.mpr
          fun k => Ultrafilter.compl_mem_iff_notMem.mp (cl.mpr k) h : {x | restrictTo Aᶜ x ∈ D x}ᶜ ∈ U.U)) ?_
        rintro x ⟨a, b⟩
        exact ⟨fun _ => a, fun _ => b⟩
      · refine Filter.mem_of_superset (Filter.inter_mem
          (cl.mp (Ultrafilter.compl_mem_iff_notMem.mpr h))
          (Ultrafilter.compl_mem_iff_notMem.mpr fun k => h (cl.mpr k))) ?_
        rintro x ⟨a, b⟩
        exact ⟨fun k => absurd a k, fun k => absurd k b⟩
    have tail : {x | ∀ a : Set.Iio x, Set.Ioi a ∈ D x} ∈ U.U :=
      Filter.mem_of_superset (U.diag (fun a => {x | restrictTo (Set.Ioi a) x ∈ D x})
        fun a => cl.mp (W.tail a)) fun x hx a => hx a.1 a.2
    have countable : {x | ∀ H : ℕ → Set (Set.Iio x), (∀ n, H n ∈ D x) → (⋂ n, H n) ∈ D x} ∈ U.U := by
      by_contra no
      have no' := Ultrafilter.compl_mem_iff_notMem.mpr no
      have ex : ∀ x, ∃ H : ℕ → Set (Set.Iio x),
          x ∈ {x | ∀ H : ℕ → Set (Set.Iio x), (∀ n, H n ∈ D x) → (⋂ n, H n) ∈ D x}ᶜ →
            (∀ n, H n ∈ D x) ∧ (⋂ n, H n) ∉ D x := fun x => by
        by_cases k : ∀ H : ℕ → Set (Set.Iio x), (∀ n, H n ∈ D x) → (⋂ n, H n) ∈ D x
        · exact ⟨fun _ => ∅, fun n => absurd k n⟩
        · push Not at k
          obtain ⟨H, a, b⟩ := k
          exact ⟨H, fun _ => ⟨a, b⟩⟩
      choose H hH using ex
      choose K hK using fun n => set_of_family U fun x => H x n
      have all := Filter.inter_mem no' (U.countable _ hK)
      have big : (⋂ n, K n) ∈ W.U := W.countable K fun n => cl.mpr
        (Filter.mem_of_superset all fun x hx => by
          have e : restrictTo (K n) x = H x n := Set.mem_iInter.mp hx.2 n
          exact (e ▸ (hH x hx.1).1 n : restrictTo (K n) x ∈ D x))
      obtain ⟨x, hx, m⟩ := U.U.nonempty_of_mem (Filter.inter_mem all (cl.mp big))
      refine (hH x hx.1).2 ?_
      have e : restrictTo (⋂ n, K n) x = ⋂ n, H x n := by
        rw [restrictTo_iInter]
        exact Set.iInter_congr fun n => Set.mem_iInter.mp hx.2 n
      exact e ▸ m
    have diag : {x | ∀ H : Set.Iio x → Set (Set.Iio x), (∀ a, H a ∈ D x) →
        {y | ∀ a < y, y ∈ H a} ∈ D x} ∈ U.U := by
      by_contra no
      have no' := Ultrafilter.compl_mem_iff_notMem.mpr no
      have ex : ∀ x, ∃ H : Set.Iio x → Set (Set.Iio x),
          x ∈ {x | ∀ H : Set.Iio x → Set (Set.Iio x), (∀ a, H a ∈ D x) →
            {y | ∀ a < y, y ∈ H a} ∈ D x}ᶜ →
            (∀ a, H a ∈ D x) ∧ {y | ∀ a < y, y ∈ H a} ∉ D x := fun x => by
        by_cases k : ∀ H : Set.Iio x → Set (Set.Iio x), (∀ a, H a ∈ D x) →
            {y | ∀ a < y, y ∈ H a} ∈ D x
        · exact ⟨fun _ => ∅, fun n => absurd k n⟩
        · push Not at k
          obtain ⟨H, a, b⟩ := k
          exact ⟨H, fun _ => ⟨a, b⟩⟩
      choose H hH using ex
      obtain ⟨K, hK⟩ := family_of_families U H
      have all := Filter.inter_mem no' hK
      have big : {y | ∀ a < y, y ∈ K a} ∈ W.U := W.diag K fun a => cl.mpr
        (Filter.mem_of_superset (Filter.inter_mem all (U.tail a)) fun x hx => by
          have e : restrictTo (K a) x = H x ⟨a, hx.2⟩ := hx.1.2 ⟨a, hx.2⟩
          exact (e ▸ (hH x hx.1.1).1 _ : restrictTo (K a) x ∈ D x))
      obtain ⟨x, hx, m⟩ := U.U.nonempty_of_mem (Filter.inter_mem all (cl.mp big))
      refine (hH x hx.1).2 ?_
      have e : restrictTo {y | ∀ a < y, y ∈ K a} x = {y | ∀ a < y, y ∈ H x a} := by
        ext y
        constructor
        · intro h a ay
          rw [← hx.2 a]
          exact h a.1 ay
        · intro h a ay
          have := h ⟨a, lt_trans ay y.2⟩ ay
          rw [← hx.2 ⟨a, lt_trans ay y.2⟩] at this
          exact this
      exact e ▸ m
    refine Filter.mem_of_superset (Filter.inter_mem mono (Filter.inter_mem inter (Filter.inter_mem
      compl (Filter.inter_mem tail (Filter.inter_mem countable diag))))) ?_
    rintro x ⟨a, b, c, d, e, f⟩
    exact isMeasure_of a b c d e f
  · intro h
    let w : DepMeasureName Ω := ⟨{x | IsMeasure (D x)}, fun x hx => hx.choose⟩
    refine ⟨decodeMeasure U w h, fun A => (mem_decodeMeasure_iff U w h A).trans ?_⟩
    constructor
    · intro m
      exact Filter.mem_of_superset m fun x ⟨hx, k⟩ => (hx.choose_spec _).mp k
    · intro m
      exact Filter.mem_of_superset (Filter.inter_mem h m) fun x ⟨hx, k⟩ =>
        ⟨hx, (hx.choose_spec _).mpr k⟩

/-- **The library's order is the textbook's**: `W ◁ U` iff `W` belongs to the ultrapower by `U`, that is,
`W` is the class of some function `D`, with no condition on the values `D x`. -/
theorem mitchell_iff_mem (W U : NormalMeasure Ω) :
    MitchellLT W U ↔ ∃ D : ∀ x : Ω, Set (Set (Set.Iio x)), ∀ A, A ∈ W.U ↔ A ∈ classOf U D := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun x => {B | ∃ h : x ∈ w.dom, B ∈ (w.localM x h).U}, hw.2⟩
  · rintro ⟨D, hD⟩
    have h := (class_normal_iff U D).mp ⟨W, hD⟩
    let w : DepMeasureName Ω := ⟨{x | IsMeasure (D x)}, fun x hx => hx.choose⟩
    refine ⟨w, h, fun A => (hD A).trans ⟨fun m => ?_, fun m => ?_⟩⟩
    · exact Filter.mem_of_superset (Filter.inter_mem h m) fun x ⟨hx, k⟩ =>
        ⟨hx, (hx.choose_spec _).mpr k⟩
    · exact Filter.mem_of_superset m fun x ⟨hx, k⟩ => (hx.choose_spec _).mp k

end LogicUnity.CrossRepo.MainMeas
