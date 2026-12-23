import LogicUnity.CrossRepo.RoadCrossRootMainMeasNames
import Mathlib.Order.Extension.Well

/-!
# Least and canonical names

What "least" and "canonical" can mean for the class of names of a measure `W` below `U`.

* `trace_small`, `trace_large`: `W` cut down to the points below `x` is never a measure, for any `x`.
* `smaller_domain`: no name has a least domain, nor a minimal one.
* `greatest_iff`: a class has a greatest name iff no initial segment carries two normal measures.
* `pointwise_least_iff`: for given well-orders at the points, only one class has a pointwise least name.
* `nameLT_wellOrder`, `exists_order`: given well-orders at the points order the measures below `U` by a
  well-order; it can be chosen so that it extends Mitchell's order.
* `common_name`, `common_name_of`: `W` has one name that is right for all members of a family of measures
  above it, if the family is indexed by `Ω`. For all measures above `W` this can fail (`MainMeasCount`).
-/

namespace LogicUnity.CrossRepo.MainMeas

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell

set_option autoImplicit false

universe u

variable {Ω : Type u} [LinearOrder Ω]

/-! ### Cutting `W` down to a segment -/

/-- No subset of the points below `x` belongs to `W`. -/
theorem trace_small (W : NormalMeasure Ω) (x : Ω) (B : Set (Set.Iio x)) :
    Subtype.val '' B ∉ W.U := fun h => by
  obtain ⟨y, ⟨z, _, rfl⟩, hy⟩ := W.U.nonempty_of_mem (Filter.inter_mem h (W.tail x))
  exact lt_asymm z.2 hy

/-- Every subset of the points below `x` is the part below `x` of a set in `W`. -/
theorem trace_large (W : NormalMeasure Ω) (x : Ω) (B : Set (Set.Iio x)) :
    ∃ A ∈ W.U, restrictTo A x = B := by
  refine ⟨Subtype.val '' B ∪ Set.Ioi x, Filter.mem_of_superset (W.tail x) Set.subset_union_right, ?_⟩
  ext y
  constructor
  · rintro (⟨z, hz, e⟩ | h)
    · exact Subtype.ext e ▸ hz
    · exact absurd y.2 (lt_asymm h)
  · exact fun h => Or.inl ⟨y, h, rfl⟩

/-- So no normal measure on a segment is `W` cut down to it, in either reading. -/
theorem no_trace (W : NormalMeasure Ω) (x : Ω) (N : NormalMeasure (Set.Iio x)) :
    (¬ ∀ B, B ∈ N.U ↔ Subtype.val '' B ∈ W.U) ∧ ¬ ∀ A ∈ W.U, restrictTo A x ∈ N.U := by
  refine ⟨fun h => trace_small W x _ ((h Set.univ).mp Filter.univ_mem), fun h => ?_⟩
  obtain ⟨A, hA, e⟩ := trace_large W x ∅
  exact N.U.empty_notMem (e ▸ h A hA)

/-! ### Changing a name at one point -/

open Classical in
/-- The name `w` with the value `N` at `x`. -/
noncomputable def change (w : DepMeasureName Ω) (x : Ω) (N : NormalMeasure (Set.Iio x)) :
    DepMeasureName Ω where
  dom := insert x w.dom
  localM y h := if e : y = x then e.symm ▸ N else w.localM y (h.resolve_left e)

theorem change_at (w : DepMeasureName Ω) (x : Ω) (N : NormalMeasure (Set.Iio x))
    (h : x ∈ (change w x N).dom) : (change w x N).localM x h = N := by
  simp [change]

theorem ne_large (U : NormalMeasure Ω) (x : Ω) : {y | y ≠ x} ∈ U.U :=
  Filter.mem_of_superset (U.tail x) fun _ h => ne_of_gt h

theorem change_represented {W U : NormalMeasure Ω} {w : DepMeasureName Ω}
    (h : RepresentedBy W U w) (x : Ω) (N : NormalMeasure (Set.Iio x)) :
    RepresentedBy W U (change w x N) := by
  refine (represented_agree h).mpr (Filter.mem_of_superset (Filter.inter_mem h.1 (ne_large U x)) ?_)
  rintro y ⟨hy, ne⟩
  refine ⟨hy, Or.inr hy, ?_⟩
  simp only [change]
  rw [dif_neg ne]

/-! ### Domains -/

/-- **There is no least and no minimal domain**: each name of `W` has a restriction to a proper
subset of its domain that is again a name of `W`. -/
theorem smaller_domain {W U : NormalMeasure Ω} {w : DepMeasureName Ω} (h : RepresentedBy W U w) :
    ∃ v, RepresentedBy W U v ∧ v.dom ⊂ w.dom ∧ v.dom ⊆ agree v w := by
  obtain ⟨x, hx⟩ := U.U.nonempty_of_mem h.1
  let v : DepMeasureName Ω := ⟨w.dom ∩ {y | y ≠ x}, fun y hy => w.localM y hy.1⟩
  refine ⟨v, (represented_agree h).mpr (Filter.mem_of_superset
    (Filter.inter_mem h.1 (ne_large U x)) fun y hy => ⟨hy.1, hy, rfl⟩),
    ⟨Set.inter_subset_left, fun s => (s hx).2 rfl⟩, fun y hy => ⟨hy, hy.1, rfl⟩⟩

/-- **A greatest name of `W`, one that extends all others, exists iff no initial segment carries two
normal measures.** In that case `U` has at most one measure below it (`pred_unique`). -/
theorem greatest_iff {W U : NormalMeasure Ω} (lt : MitchellLT W U) :
    (∃ v, RepresentedBy W U v ∧ ∀ w, RepresentedBy W U w → w.dom ⊆ agree w v) ↔
      ∀ x : Ω, Subsingleton (NormalMeasure (Set.Iio x)) := by
  constructor
  · rintro ⟨v, hv, great⟩ x
    have one : ∀ N : NormalMeasure (Set.Iio x), ∃ k, N = v.localM x k := fun N => by
      obtain ⟨h, k, e⟩ := great _ (change_represented hv x N) (Or.inl rfl)
      exact ⟨k, (change_at v x N h).symm.trans e⟩
    refine ⟨fun M N => ?_⟩
    obtain ⟨k, e⟩ := one M
    obtain ⟨_, f⟩ := one N
    exact e.trans f.symm
  · intro sub
    obtain ⟨w, hw⟩ := lt
    let v : DepMeasureName Ω :=
      ⟨{x | Nonempty (NormalMeasure (Set.Iio x))}, fun _ h => Classical.choice h⟩
    have ext : ∀ w : DepMeasureName Ω, w.dom ⊆ agree w v := fun w x hx =>
      ⟨hx, ⟨w.localM x hx⟩, (sub x).elim _ _⟩
    exact ⟨v, (represented_agree hw).mpr (Filter.mem_of_superset hw.1 (ext w)), fun w _ => ext w⟩

theorem pred_unique (sub : ∀ x : Ω, Subsingleton (NormalMeasure (Set.Iio x))) {W₁ W₂ U : NormalMeasure Ω}
    (h₁ : MitchellLT W₁ U) (h₂ : MitchellLT W₂ U) : W₁ = W₂ := by
  obtain ⟨w, hw⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have rep := (represented_agree hw).mpr (Filter.mem_of_superset (Filter.inter_mem hw.1 hv.1)
    fun x (hx : x ∈ w.dom ∧ x ∈ v.dom) => ⟨hx.1, hx.2, (sub x).elim _ _⟩)
  exact measure_ext fun A => (rep.2 A).trans (hv.2 A).symm

/-! ### Well-orders at the points -/

section Orders

variable (r : ∀ x : Ω, NormalMeasure (Set.Iio x) → NormalMeasure (Set.Iio x) → Prop)

/-- The points at which the first name is smaller for `r`. -/
def less (w v : DepMeasureName Ω) : Set Ω :=
  {x | ∃ (h : x ∈ w.dom) (k : x ∈ v.dom), r x (w.localM x h) (v.localM x k)}

/-- The order on the measures below `U` given by `r` at almost all points. -/
def nameLT (U : NormalMeasure Ω) (W₁ W₂ : Pred U) : Prop :=
  ∃ w v : Name U, value U w = W₁ ∧ value U v = W₂ ∧ less r w.1 v.1 ∈ U.U

/-- The order does not depend on the names. -/
theorem nameLT_value {U : NormalMeasure Ω} {w v : Name U} :
    nameLT r U (value U w) (value U v) ↔ less r w.1 v.1 ∈ U.U := by
  constructor
  · rintro ⟨w', v', ew, ev, h⟩
    refine Filter.mem_of_superset
      (Filter.inter_mem h (Filter.inter_mem (value_eq_iff.mp ew) (value_eq_iff.mp ev))) ?_
    rintro x ⟨⟨_, _, l⟩, ⟨_, a, e⟩, ⟨_, b, f⟩⟩
    exact ⟨a, b, e ▸ f ▸ l⟩
  · exact fun h => ⟨w, v, rfl, rfl, h⟩

/-- **Well-orders of the measures at the points give a well-order of the measures below `U`.** So
each nonempty set of measures below `U` has a least one for it, and this depends on the well-orders. -/
theorem nameLT_wellOrder [∀ x, IsWellOrder _ (r x)] (U : NormalMeasure Ω) :
    IsWellOrder (Pred U) (nameLT r U) := by
  have wf : WellFounded (nameLT r U) := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    choose w hw using fun n => value_surjective U (f n)
    have st : ∀ n, less r (w (n + 1)).1 (w n).1 ∈ U.U := fun n => by
      have := hf n
      rw [← hw, ← hw] at this
      exact (nameLT_value r).mp this
    obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable _ st)
    have hx' := Set.mem_iInter.mp hx
    have dm : ∀ n, x ∈ (w n).1.dom := fun n => (hx' n).choose_spec.choose
    exact (wellFounded_iff_isEmpty_descending_chain.mp
      (IsWellFounded.wf : WellFounded (r x))).false
      ⟨fun n => (w n).1.localM x (dm n), fun n => (hx' n).choose_spec.choose_spec⟩
  have tri : ∀ a b : Pred U, nameLT r U a b ∨ a = b ∨ nameLT r U b a := by
    intro a b
    obtain ⟨w, rfl⟩ := value_surjective U a
    obtain ⟨v, rfl⟩ := value_surjective U b
    rw [nameLT_value, nameLT_value, value_eq_iff, ← Ultrafilter.union_mem_iff,
      ← Ultrafilter.union_mem_iff]
    refine Filter.mem_of_superset (Filter.inter_mem w.2 v.2) ?_
    rintro x ⟨a, b⟩
    rcases trichotomous_of (r x) (w.1.localM x a) (v.1.localM x b) with h | h | h
    · exact Or.inl ⟨a, b, h⟩
    · exact Or.inr (Or.inl ⟨a, b, h⟩)
    · exact Or.inr (Or.inr ⟨b, a, h⟩)
  exact { wf := wf, trichotomous := fun a b h k => (tri a b).resolve_left h |>.resolve_right k }

/-- If `r x` contains Mitchell's order at every `x`, then the order contains Mitchell's order. -/
theorem nameLT_of_mitchell (hr : ∀ x M N, MitchellLT M N → r x M N) {U : NormalMeasure Ω}
    {W₁ W₂ : Pred U} (h : MitchellLT W₁.1 W₂.1) : nameLT r U W₁ W₂ := by
  obtain ⟨w, rfl⟩ := value_surjective U W₁
  obtain ⟨v, rfl⟩ := value_surjective U W₂
  exact (nameLT_value r).mpr (Filter.mem_of_superset (value_lt_iff.mp h)
    fun x ⟨a, b, l⟩ => ⟨a, b, hr x _ _ l⟩)

/-- One choice of well-orders at the points orders the measures below every `U` by a well-order that
contains Mitchell's order. -/
theorem exists_order [WellFoundedLT Ω] :
    ∃ r : ∀ x : Ω, NormalMeasure (Set.Iio x) → NormalMeasure (Set.Iio x) → Prop,
      (∀ x, IsWellOrder _ (r x)) ∧ ∀ U : NormalMeasure Ω, IsWellOrder (Pred U) (nameLT r U) ∧
        ∀ W₁ W₂ : Pred U, MitchellLT W₁.1 W₂.1 → nameLT r U W₁ W₂ := by
  choose r hr using fun x : Ω =>
    haveI : IsWellFounded (NormalMeasure (Set.Iio x)) MitchellLT := ⟨mitchellLT_wellFounded⟩
    IsWellFounded.exists_well_order_ge (MitchellLT (Ω := Set.Iio x))
  haveI := fun x => (hr x).2
  exact ⟨r, fun x => (hr x).2, fun U => ⟨nameLT_wellOrder r U,
    fun _ _ h => nameLT_of_mitchell r (fun x M N l => (hr x).1 M N l) h⟩⟩

/-- The name with the least measure at every point that has one. -/
noncomputable def leastName [∀ x, IsWellOrder _ (r x)] : DepMeasureName Ω where
  dom := {x | Nonempty (NormalMeasure (Set.Iio x))}
  localM x h := (IsWellFounded.wf : WellFounded (r x)).min Set.univ (@Set.univ_nonempty _ h)

/-- **Only one class has a name that is least at every point**: the class of `leastName`. -/
theorem pointwise_least_iff [∀ x, IsWellOrder _ (r x)] {W U : NormalMeasure Ω} :
    (∃ w, RepresentedBy W U w ∧ ∀ v, RepresentedBy W U v →
      ∀ x (h : x ∈ w.dom) (k : x ∈ v.dom), ¬ r x (v.localM x k) (w.localM x h)) ↔
      RepresentedBy W U (leastName r) := by
  constructor
  · rintro ⟨w, hw, least⟩
    refine (represented_agree hw).mpr (Filter.mem_of_superset hw.1 fun x hx => ?_)
    have k : x ∈ (leastName r).dom := ⟨w.localM x hx⟩
    refine ⟨hx, k, ?_⟩
    have a := least _ (change_represented hw x ((leastName r).localM x k)) x hx (Or.inl rfl)
    rw [change_at] at a
    have b : ¬ r x (w.localM x hx) ((leastName r).localM x k) :=
      (IsWellFounded.wf : WellFounded (r x)).not_lt_min Set.univ (Set.mem_univ _)
    rcases trichotomous_of (r x) (w.localM x hx) ((leastName r).localM x k) with h | h | h
    exacts [absurd h b, h, absurd h a]
  · exact fun h => ⟨_, h, fun v _ x _ k =>
      (IsWellFounded.wf : WellFounded (r x)).not_lt_min Set.univ (Set.mem_univ _)⟩

end Orders

/-! ### One name for many measures above `W` -/

/-- **Gluing.** Measures `U a` and names `w a`, for `a` in `Ω`, such that equal measures have names in
the same class. Then one name is in the class of `w a` over `U a`, for all `a`. -/
theorem common_name (U : Ω → NormalMeasure Ω) (w : Ω → DepMeasureName Ω)
    (hd : ∀ a, (w a).dom ∈ (U a).U)
    (hc : ∀ a b, U b = U a → agree (w b) (w a) ∈ (U a).U) :
    ∃ v : DepMeasureName Ω, ∀ a, agree v (w a) ∈ (U a).U := by
  classical
  have sep : ∀ a b, ∃ A, U a ≠ U b → A ∈ (U a).U ∧ A ∉ (U b).U := fun a b => by
    by_cases h : U a = U b
    · exact ⟨∅, fun n => absurd h n⟩
    · obtain ⟨A, hA⟩ := exists_sep h
      exact ⟨A, fun _ => hA⟩
  choose A hA using sep
  let T : Ω → Set Ω := fun a => {x | a < x ∧ x ∈ (w a).dom ∧
    ∀ c < x, U a ≠ U c → x ∈ A a c ∧ x ∉ A c a}
  have hT : ∀ a, T a ∈ (U a).U := by
    intro a
    refine Filter.mem_of_superset (Filter.inter_mem ((U a).tail a) (Filter.inter_mem (hd a)
      ((U a).diag (fun c => {x | U a ≠ U c → x ∈ A a c ∧ x ∉ A c a}) fun c => ?_))) fun x hx => hx
    by_cases h : U a = U c
    · exact Filter.mem_of_superset Filter.univ_mem fun x _ n => absurd h n
    · exact Filter.mem_of_superset (Filter.inter_mem (hA a c h).1
        (Ultrafilter.compl_mem_iff_notMem.mpr (hA c a (Ne.symm h)).2)) fun x hx _ => hx
  let v : DepMeasureName Ω :=
    ⟨{x | ∃ b, x ∈ T b}, fun x h => (w h.choose).localM x h.choose_spec.2.1⟩
  refine ⟨v, fun a => ?_⟩
  refine Filter.mem_of_superset (Filter.inter_mem (hT a)
    ((U a).diag (fun b => {x | U b = U a → x ∈ agree (w b) (w a)}) fun b => ?_)) ?_
  · by_cases h : U b = U a
    · exact Filter.mem_of_superset (hc a b h) fun x hx _ => hx
    · exact Filter.mem_of_superset Filter.univ_mem fun x _ n => absurd n h
  · rintro x ⟨ha, same⟩
    have hx : ∃ b, x ∈ T b := ⟨a, ha⟩
    have hb := hx.choose_spec
    have e : U hx.choose = U a := by
      by_contra n
      exact (hb.2.2 a ha.1 n).2 (ha.2.2 _ hb.1 (Ne.symm n)).1
    obtain ⟨p, q, f⟩ := same _ hb.1 e
    exact ⟨hx, q, f⟩

/-- **A measure `W` has one name that represents it over every member of a family of measures above
it**, if the family is indexed by `Ω`. -/
theorem common_name_of {W : NormalMeasure Ω} (U : Ω → NormalMeasure Ω)
    (h : ∀ a, MitchellLT W (U a)) : ∃ v : DepMeasureName Ω, ∀ a, RepresentedBy W (U a) v := by
  choose w hw using h
  obtain ⟨v, hv⟩ := common_name U w (fun a => (hw a).1) fun a b e =>
    (represented_agree (e ▸ hw b)).mp (hw a)
  exact ⟨v, fun a => (represented_agree (hw a)).mpr (agree_symm v (w a) ▸ hv a)⟩

end LogicUnity.CrossRepo.MainMeas
