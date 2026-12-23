import LogicUnity.CrossRepo.MitchellRankTransfinite

/-!
# Names for the measures below a normal measure

`Ω` is a linear order, `U` a normal measure on it, `w` a dependent name (`DepMeasureName`): a normal
measure on the points below `x`, for `x` in a set `w.dom`.

* `set_of_family`: subsets `A x` of the initial segments come from one set, for almost all `x`.
* `same_iff`: two names with large domain give the same measure iff they agree on a set in `U`.
* `predEquiv`: the measures below `U` correspond to the classes of names.
* `name_of_family`: names inside the initial segments come from one name, set by set.
* `below_iff`: for `W₁`, `W₂` below `U` with names `w₁`, `w₂`: `W₁ ◁ W₂` iff `w₁ x ◁ w₂ x` for almost all `x`.

No measure is shown to exist. A measure below `U` exists iff almost all initial segments carry one.
-/

namespace LogicUnity.CrossRepo.MainMeas

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell

set_option autoImplicit false

universe u

variable {Ω : Type u} [LinearOrder Ω]

theorem measure_ext {M N : NormalMeasure Ω} (h : ∀ A : Set Ω, A ∈ M.U ↔ A ∈ N.U) : M = N := by
  have e : M.U = N.U := Ultrafilter.ext h
  cases M; cases N; cases e; rfl

/-- Two measures that differ are told apart by a set in the first and not in the second. -/
theorem exists_sep {M N : NormalMeasure Ω} (h : M ≠ N) : ∃ A, A ∈ M.U ∧ A ∉ N.U := by
  by_contra no
  push Not at no
  refine h (measure_ext fun A => ⟨no A, fun hA => ?_⟩)
  by_contra hn
  exact Ultrafilter.compl_mem_iff_notMem.mp (no Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hn)) hA

/-- A property and its limit along `U` agree almost everywhere. -/
theorem ae_iff_limit (U : NormalMeasure Ω) (P : Ω → Prop) :
    {x | P x ↔ {y | P y} ∈ U.U} ∈ U.U := by
  by_cases h : {y | P y} ∈ U.U
  · exact Filter.mem_of_superset h fun x hx => ⟨fun _ => h, fun _ => hx⟩
  · exact Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr h)
      fun x hx => ⟨fun p => absurd p hx, fun p => absurd p h⟩

/-- **Subsets of the initial segments come from one set**, for almost all `x`. -/
theorem set_of_family (U : NormalMeasure Ω) (A : ∀ x : Ω, Set (Set.Iio x)) :
    ∃ B : Set Ω, {x | restrictTo B x = A x} ∈ U.U := by
  refine ⟨{a | {x | ∃ h : a < x, (⟨a, h⟩ : Set.Iio x) ∈ A x} ∈ U.U}, ?_⟩
  refine Filter.mem_of_superset
    (U.diag (fun a => {x | (∃ h : a < x, (⟨a, h⟩ : Set.Iio x) ∈ A x) ↔
      {y | ∃ h : a < y, (⟨a, h⟩ : Set.Iio y) ∈ A y} ∈ U.U}) fun a => ae_iff_limit U _) ?_
  intro x hx
  ext a
  exact (hx a.1 a.2).symm.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨a.2, h⟩⟩

/-- The points at which two names are both defined and agree. -/
def agree (w v : DepMeasureName Ω) : Set Ω :=
  {x | ∃ (h : x ∈ w.dom) (k : x ∈ v.dom), w.localM x h = v.localM x k}

theorem agree_symm (w v : DepMeasureName Ω) : agree w v = agree v w := by
  ext x; exact ⟨fun ⟨h, k, e⟩ => ⟨k, h, e.symm⟩, fun ⟨h, k, e⟩ => ⟨k, h, e.symm⟩⟩

/-- Names that agree on a set in `U` give the same sets. -/
theorem pullback_mem_of_agree {U : NormalMeasure Ω} {w v : DepMeasureName Ω}
    (h : agree w v ∈ U.U) {A : Set Ω} (hA : pullback w A ∈ U.U) : pullback v A ∈ U.U := by
  refine Filter.mem_of_superset (U.U.inter_mem h hA) ?_
  rintro x ⟨⟨hw, hv, e⟩, _, m⟩
  exact ⟨hv, e ▸ m⟩

/-- **Two names give the same measure below `U` iff they agree on a set in `U`.** -/
theorem same_iff (U : NormalMeasure Ω) {w v : DepMeasureName Ω}
    (hw : w.dom ∈ U.U) (hv : v.dom ∈ U.U) :
    decodeMeasure U w hw = decodeMeasure U v hv ↔ agree w v ∈ U.U := by
  classical
  constructor
  · intro e
    by_contra no
    have dif : (agree w v)ᶜ ∩ (w.dom ∩ v.dom) ∈ U.U :=
      U.U.inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr no) (U.U.inter_mem hw hv)
    have ne : ∀ x (h : x ∈ (agree w v)ᶜ ∩ (w.dom ∩ v.dom)),
        ∃ A, A ∈ (w.localM x h.2.1).U ∧ A ∉ (v.localM x h.2.2).U := fun x h =>
      exists_sep fun q => h.1 ⟨h.2.1, h.2.2, q⟩
    choose A hA using ne
    obtain ⟨B, hB⟩ := set_of_family U fun x =>
      if h : x ∈ (agree w v)ᶜ ∩ (w.dom ∩ v.dom) then A x h else ∅
    have key : ∀ x ∈ {x | restrictTo B x = if h : x ∈ (agree w v)ᶜ ∩ (w.dom ∩ v.dom)
        then A x h else ∅} ∩ ((agree w v)ᶜ ∩ (w.dom ∩ v.dom)),
        x ∈ pullback w B ∧ x ∉ pullback v B := by
      rintro x ⟨hx, h⟩
      have hx' : restrictTo B x = A x h := by
        have := hx
        simp only [Set.mem_setOf_eq] at this
        rwa [dif_pos h] at this
      refine ⟨⟨h.2.1, hx' ▸ (hA x h).1⟩, ?_⟩
      rintro ⟨k, m⟩
      exact (hA x h).2 (hx' ▸ m)
    have big := U.U.inter_mem hB dif
    have m1 : B ∈ (decodeMeasure U w hw).U :=
      (mem_decodeMeasure_iff U w hw B).mpr (Filter.mem_of_superset big fun x hx => (key x hx).1)
    rw [e] at m1
    obtain ⟨x, hx, m⟩ := U.U.nonempty_of_mem (U.U.inter_mem big m1)
    exact (key x hx).2 m
  · intro h
    refine measure_ext fun A => ⟨fun m => ?_, fun m => ?_⟩
    · exact pullback_mem_of_agree h m
    · exact pullback_mem_of_agree (agree_symm w v ▸ h) m

/-- The same for two representations of one measure. -/
theorem represented_agree {W U : NormalMeasure Ω} {w v : DepMeasureName Ω}
    (hw : RepresentedBy W U w) : RepresentedBy W U v ↔ agree w v ∈ U.U := by
  have ew : decodeMeasure U w hw.1 = W := measure_ext fun A => (hw.2 A).symm
  constructor
  · intro hv
    have ev : decodeMeasure U v hv.1 = W := measure_ext fun A => (hv.2 A).symm
    exact (same_iff U hw.1 hv.1).mp (ew.trans ev.symm)
  · intro h
    refine ⟨Filter.mem_of_superset h fun x hx => hx.2.1, fun A => (hw.2 A).trans ?_⟩
    exact ⟨pullback_mem_of_agree h, pullback_mem_of_agree (agree_symm w v ▸ h)⟩

/-! ### The measures below `U` are the classes of names -/

/-- The names with large domain. -/
abbrev Name (U : NormalMeasure Ω) := {w : DepMeasureName Ω // w.dom ∈ U.U}

/-- Agreement on a set in `U`. -/
def nameSetoid (U : NormalMeasure Ω) : Setoid (Name U) where
  r w v := agree w.1 v.1 ∈ U.U
  iseqv :=
    { refl := fun w => Filter.mem_of_superset w.2 fun _ h => ⟨h, h, rfl⟩
      symm := fun {w v} h => agree_symm w.1 v.1 ▸ h
      trans := fun {_ _ _} h k => Filter.mem_of_superset (Filter.inter_mem h k)
        fun _ ⟨⟨a, _, e⟩, ⟨_, c, f⟩⟩ => ⟨a, c, e.trans f⟩ }

/-- The measures below `U`. -/
abbrev Pred (U : NormalMeasure Ω) := {W : NormalMeasure Ω // MitchellLT W U}

/-- The measure of a name. -/
noncomputable def value (U : NormalMeasure Ω) (w : Name U) : Pred U :=
  ⟨decodeMeasure U w.1 w.2, decodeMeasure_mitchellLT U w.1 w.2⟩

theorem value_eq_iff {U : NormalMeasure Ω} {w v : Name U} :
    value U w = value U v ↔ agree w.1 v.1 ∈ U.U :=
  Subtype.ext_iff.trans (same_iff U w.2 v.2)

theorem value_surjective (U : NormalMeasure Ω) : Function.Surjective (value U) := by
  rintro ⟨W, w, hd, hw⟩
  exact ⟨⟨w, hd⟩, Subtype.ext (measure_ext fun A => (hw A).symm)⟩

/-- **The measures below `U` correspond to the classes of names.** -/
noncomputable def predEquiv (U : NormalMeasure Ω) : Quotient (nameSetoid U) ≃ Pred U :=
  Equiv.ofBijective (Quotient.lift (value U) fun _ _ h => value_eq_iff.mpr h)
    ⟨by
      rintro ⟨w⟩ ⟨v⟩ h
      exact Quotient.sound (value_eq_iff.mp h),
     fun W => (value_surjective U W).imp' (Quotient.mk _) fun _ h => h⟩

theorem predEquiv_mk (U : NormalMeasure Ω) (w : Name U) :
    predEquiv U (Quotient.mk (nameSetoid U) w) = value U w := rfl

/-! ### A name from names in the initial segments -/

/-- The limit of ultrafilters on one initial segment, given at almost all `x`. -/
theorem limit_measure (U : NormalMeasure Ω) (v : ∀ x : Ω, DepMeasureName (Set.Iio x)) (a : Ω)
    (ha : {x | ∃ h : a < x, (⟨a, h⟩ : Set.Iio x) ∈ (v x).dom} ∈ U.U) :
    ∃ N : NormalMeasure (Set.Iio a), ∀ B : Set (Set.Iio a), B ∈ N.U ↔
      {x | ∃ (h : a < x) (k : (⟨a, h⟩ : Set.Iio x) ∈ (v x).dom),
        B ∈ (transportNormalMeasure (iioSubIso ⟨a, h⟩).symm ((v x).localM ⟨a, h⟩ k)).U} ∈ U.U := by
  let N : ∀ x, (∃ h : a < x, (⟨a, h⟩ : Set.Iio x) ∈ (v x).dom) → NormalMeasure (Set.Iio a) :=
    fun x h => transportNormalMeasure (iioSubIso ⟨a, h.1⟩).symm ((v x).localM ⟨a, h.1⟩ h.2)
  let S : Set (Set.Iio a) → Set Ω := fun B => {x | ∃ h, B ∈ (N x h).U}
  have eS : ∀ B, S B = {x | ∃ (h : a < x) (k : (⟨a, h⟩ : Set.Iio x) ∈ (v x).dom),
      B ∈ (transportNormalMeasure (iioSubIso ⟨a, h⟩).symm ((v x).localM ⟨a, h⟩ k)).U} := by
    intro B; ext x
    exact ⟨fun ⟨h, m⟩ => ⟨h.1, h.2, m⟩, fun ⟨h, k, m⟩ => ⟨⟨h, k⟩, m⟩⟩
  have mono : ∀ {B C}, B ⊆ C → S B ⊆ S C := fun hBC x ⟨h, m⟩ =>
    ⟨h, Filter.mem_of_superset m hBC⟩
  let F : Filter (Set.Iio a) :=
    { sets := {B | S B ∈ U.U}
      univ_sets := Filter.mem_of_superset ha fun x h => ⟨h, Filter.univ_mem⟩
      sets_of_superset := fun h hBC => Filter.mem_of_superset h (mono hBC)
      inter_sets := fun h k => Filter.mem_of_superset (Filter.inter_mem h k)
        fun x ⟨⟨p, m⟩, ⟨_, n⟩⟩ => ⟨p, Filter.inter_mem m n⟩ }
  have hF : ∀ B, B ∈ F ↔ S B ∈ U.U := fun _ => Iff.rfl
  have ult : ∀ B, Bᶜ ∉ F ↔ B ∈ F := by
    intro B
    rw [hF, hF]
    constructor
    · intro h
      refine Filter.mem_of_superset (Filter.inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr h) ha) ?_
      rintro x ⟨hx, p⟩
      refine ⟨p, ?_⟩
      by_contra n
      exact hx ⟨p, Ultrafilter.compl_mem_iff_notMem.mpr n⟩
    · intro h k
      obtain ⟨x, ⟨p, m⟩, ⟨_, n⟩⟩ := U.U.nonempty_of_mem (Filter.inter_mem h k)
      exact Ultrafilter.compl_mem_iff_notMem.mp n m
  refine ⟨⟨Ultrafilter.ofComplNotMemIff F ult, fun b => ?_, fun H hH => ?_, fun H hH => ?_⟩,
    fun B => by rw [← eS B]; exact Iff.rfl⟩
  · change S _ ∈ U.U
    exact Filter.mem_of_superset ha fun x h => ⟨h, (N x h).tail b⟩
  · change S _ ∈ U.U
    refine Filter.mem_of_superset (Filter.inter_mem ha (U.countable (fun n => S (H n)) hH)) ?_
    rintro x ⟨p, hx⟩
    exact ⟨p, (N x p).countable H fun n => (Set.mem_iInter.mp hx n).2⟩
  · have all : {x | ∀ b < x, ∀ h : b < a, x ∈ S (H ⟨b, h⟩)} ∈ U.U := by
      refine U.diag (fun b => {x | ∀ h : b < a, x ∈ S (H ⟨b, h⟩)}) fun b => ?_
      by_cases h : b < a
      · exact Filter.mem_of_superset (hH ⟨b, h⟩) fun x hx _ => hx
      · exact Filter.mem_of_superset Filter.univ_mem fun x _ h' => absurd h' h
    change S _ ∈ U.U
    refine Filter.mem_of_superset (Filter.inter_mem ha all) ?_
    rintro x ⟨p, hx⟩
    exact ⟨p, (N x p).diag H fun b => (hx b.1 (b.2.trans p.1) b.2).2⟩

/-- **Names inside the initial segments come from one name**: for each set `A` and almost all `x`,
the pullbacks of `A` below `x` are the same. -/
theorem name_of_family (U : NormalMeasure Ω) (v : ∀ x : Ω, DepMeasureName (Set.Iio x)) :
    ∃ w : DepMeasureName Ω, ∀ A : Set Ω,
      {x | restrictTo (pullback w A) x = pullback (v x) (restrictTo A x)} ∈ U.U := by
  let w : DepMeasureName Ω :=
    ⟨{a | {x | ∃ h : a < x, (⟨a, h⟩ : Set.Iio x) ∈ (v x).dom} ∈ U.U},
      fun a ha => (limit_measure U v a ha).choose⟩
  have hw : ∀ (a : Ω) (A : Set Ω), a ∈ pullback w A ↔
      {x | ∃ h : a < x, (⟨a, h⟩ : Set.Iio x) ∈ pullback (v x) (restrictTo A x)} ∈ U.U := by
    intro a A
    constructor
    · rintro ⟨ha, m⟩
      refine Filter.mem_of_superset (((limit_measure U v a ha).choose_spec _).mp m) ?_
      rintro x ⟨h, k, n⟩
      exact ⟨h, k, n⟩
    · intro m
      have ha : a ∈ w.dom := Filter.mem_of_superset m fun x ⟨h, k, _⟩ => ⟨h, k⟩
      refine ⟨ha, ((limit_measure U v a ha).choose_spec _).mpr (Filter.mem_of_superset m ?_)⟩
      rintro x ⟨h, k, n⟩
      exact ⟨h, k, n⟩
  refine ⟨w, fun A => ?_⟩
  refine Filter.mem_of_superset (U.diag (fun a => {x |
    (∃ h : a < x, (⟨a, h⟩ : Set.Iio x) ∈ pullback (v x) (restrictTo A x)) ↔
    {y | ∃ h : a < y, (⟨a, h⟩ : Set.Iio y) ∈ pullback (v y) (restrictTo A y)} ∈ U.U})
    fun a => ae_iff_limit U _) ?_
  intro x hx
  ext a
  exact (hw a.1 A).trans ((hx a.1 a.2).symm.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨a.2, h⟩⟩)

/-! ### Mitchell's order below `U` -/

/-- The points at which the first name is below the second. -/
def below (w v : DepMeasureName Ω) : Set Ω :=
  {x | ∃ (h : x ∈ w.dom) (k : x ∈ v.dom), MitchellLT (w.localM x h) (v.localM x k)}

/-- **Mitchell's order on the measures below `U` is the order of the names at almost all points.** -/
theorem below_iff {W₁ W₂ U : NormalMeasure Ω} {w₁ w₂ : DepMeasureName Ω}
    (h₁ : RepresentedBy W₁ U w₁) (h₂ : RepresentedBy W₂ U w₂) :
    MitchellLT W₁ W₂ ↔ below w₁ w₂ ∈ U.U := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    have rep : RepresentedBy W₁ U (compDepName v w₂) :=
      ⟨(h₂.2 _).mp hv.1, fun A => by rw [pullback_compDepName, ← h₂.2, ← hv.2]⟩
    refine Filter.mem_of_superset ((represented_agree h₁).mp rep) ?_
    rintro x ⟨a, b, e⟩
    refine ⟨a, b.1, ?_⟩
    rw [e]
    exact compDepName_localM_mitchellLT v w₂ x b
  · intro h
    let v : ∀ x : Ω, DepMeasureName (Set.Iio x) := fun x =>
      if hx : x ∈ below w₁ w₂ then hx.choose_spec.choose_spec.choose
      else ⟨∅, fun _ h => absurd h (Set.notMem_empty _)⟩
    have hv : ∀ x ∈ below w₁ w₂, ∃ (a : x ∈ w₁.dom) (b : x ∈ w₂.dom),
        RepresentedBy (w₁.localM x a) (w₂.localM x b) (v x) := by
      intro x hx
      refine ⟨hx.choose, hx.choose_spec.choose, ?_⟩
      simp only [v, dif_pos hx]
      exact hx.choose_spec.choose_spec.choose_spec
    obtain ⟨w, hw⟩ := name_of_family U v
    have rep : ∀ A : Set Ω, A ∈ W₁.U ↔ pullback w A ∈ W₂.U := by
      intro A
      rw [h₁.2 A, h₂.2 (pullback w A)]
      have good := U.U.inter_mem h (hw A)
      constructor
      · intro m
        refine Filter.mem_of_superset (U.U.inter_mem good m) ?_
        rintro x ⟨⟨hx, e⟩, _, n⟩
        obtain ⟨a, b, r⟩ := hv x hx
        refine ⟨b, ?_⟩
        rw [show restrictTo (pullback w A) x = _ from e]
        exact (r.2 _).mp n
      · intro m
        refine Filter.mem_of_superset (U.U.inter_mem good m) ?_
        rintro x ⟨⟨hx, e⟩, _, n⟩
        obtain ⟨a, b, r⟩ := hv x hx
        rw [show restrictTo (pullback w A) x = _ from e] at n
        exact ⟨a, (r.2 _).mpr n⟩
    refine ⟨w, ?_, rep⟩
    rw [← pullback_univ]
    exact (rep _).mp Filter.univ_mem

theorem value_represented (U : NormalMeasure Ω) (w : Name U) :
    RepresentedBy (value U w).1 U w.1 := ⟨w.2, fun _ => Iff.rfl⟩

theorem value_lt_iff {U : NormalMeasure Ω} {w v : Name U} :
    MitchellLT (value U w).1 (value U v).1 ↔ below w.1 v.1 ∈ U.U :=
  below_iff (value_represented U w) (value_represented U v)

end LogicUnity.CrossRepo.MainMeas
