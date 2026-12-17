import LogicUnity.CrossRepo.TriplesMeasureSeeds

/-!
# Dependent Measure Names, Mitchell-Order Equivalence, and Finite Responder Preservation (`MEASURE`)

Addresses `ROADMAP.md` Queue target **MEASURE** (components 3 and 7; criterion `REPORT.md` §V M2):

1. **Dependent measure names & exact Mitchell order (`DepMeasureName`, `decodeMeasure`, `MitchellLT`)**:
   - A `DepMeasureName Ω` assigns to `U`-almost every `ξ : Ω` a `NormalMeasure (Set.Iio ξ)`.
   - Its pullback `pullback w A = {ξ ∈ w.dom | A ∩ Iio ξ ∈ w(ξ)}` decodes to a genuine
     `NormalMeasure Ω` (`decodeMeasure U w hdom`).
   - `MitchellLT W U` (`∃ w, w.dom ∈ U.U ∧ ∀ A, A ∈ W.U ↔ pullback w A ∈ U.U`) is:
     * non-vacuous iff `U` concentrates on measurables (`exists_mitchellLT_iff_concentrates_on_measurables`),
     * irreflexive (`mitchellLT_irrefl`, via well-founded diagonalization on `Ω`),
     * transitive (`mitchellLT_trans`, via dependent name composition `compDepName`),
     * asymmetric (`mitchellLT_asymm`), and
     * **well-founded** (`mitchellLT_wellFounded`, via countable completeness + `WellFoundedLT Ω`).

2. **Model-relative Boolean test algebras (`TestAlgebra`, `RepresentedOn`, `MitchellLTOn`)**:
   - Exactness on separating algebras (`representedOn_iff_representedBy_of_separating`).
   - Exact refutation of insufficient algebras (`insufficient_algebra_cannot_decide`,
     `trivial_algebra_false_self_edge`): two measures agreeing on `𝒜` with different true
     Mitchell edges cannot be separated by `MitchellLTOn 𝒜`.

3. **Recursive finite diagram grammar (`TestExpr`, `evalExpr`, `generatedAlgebra`)**:
   - Boolean tests + dependent-measure pullbacks `pull m e`, compositional pullback laws
     (`evalExpr_pull_inter`, `evalExpr_pull_neg`, `evalExpr_pull_comp`), and countable
     pullback-closed generated algebras (`generatedAlgebra_countable`, `generatedAlgebra_pullbackClosed`).

4. **Dependent binary lifts (`BinLift`) & preservation by finite responders and shifts (`IterUlt`)**:
   - `BinLift U R` lifts binary/dependent relations `R : Ω → Ω → Prop` (families indexed by
     lower seeds) to `IterUlt U`.
   - `seed_window_preserves_testExpr_and_binLift`: finite `EarlierReflect` responders at
     `(seed i, seed (i+1), seed (i+2))` simultaneously preserve `<`, `T`, all `MemLift U (evalExpr e)`
     for any finite `E : Finset (TestExpr ι μ)`, and all `BinLift U R` for any finite `ℬ`.
   - `shift_preserves_testExpr_and_binLift`: all functorial shift embeddings preserve `<`, `T`,
     `MemLift` of all `TestExpr`, and all `BinLift`.
   - `mitchell_pair_decision`: exact dichotomy deciding whether a candidate dependent name `w`
     witnesses `W ◁ U` via finite names kept by the responders.
   - `countable_model_representation`: model-relative representation theorem for a countable
     pullback-closed test algebra (REPORT §V M2).
-/

namespace LogicUnity.CrossRepo.MeasureDependentMitchell

open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds

universe u

section DependentMeasureNames

variable {Ω : Type u} [LinearOrder Ω]

/-- Restrict a subset `A : Set Ω` to the initial segment `Set.Iio ξ`. -/
def restrictTo (A : Set Ω) (ξ : Ω) : Set (Set.Iio ξ) :=
  {x : Set.Iio ξ | (x : Ω) ∈ A}

@[simp] theorem mem_restrictTo {A : Set Ω} {ξ : Ω} {x : Set.Iio ξ} :
    x ∈ restrictTo A ξ ↔ (x : Ω) ∈ A := Iff.rfl

theorem restrictTo_univ (ξ : Ω) : restrictTo (Set.univ : Set Ω) ξ = Set.univ := rfl

theorem restrictTo_empty (ξ : Ω) : restrictTo (∅ : Set Ω) ξ = ∅ := rfl

theorem restrictTo_compl (A : Set Ω) (ξ : Ω) :
    restrictTo Aᶜ ξ = (restrictTo A ξ)ᶜ := rfl

theorem restrictTo_inter (A B : Set Ω) (ξ : Ω) :
    restrictTo (A ∩ B) ξ = restrictTo A ξ ∩ restrictTo B ξ := rfl

theorem restrictTo_iInter {ι : Type*} (H : ι → Set Ω) (ξ : Ω) :
    restrictTo (⋂ i, H i) ξ = ⋂ i, restrictTo (H i) ξ := by
  ext x; simp [restrictTo]

theorem restrictTo_mono {A B : Set Ω} (hAB : A ⊆ B) (ξ : Ω) :
    restrictTo A ξ ⊆ restrictTo B ξ :=
  fun _ hx => hAB hx

/-- A dependent measure name on `Ω` assigns to each `ξ ∈ dom` a normal measure on `Set.Iio ξ`. -/
structure DepMeasureName (Ω : Type u) [LinearOrder Ω] where
  dom : Set Ω
  localM : ∀ ξ : Ω, ξ ∈ dom → NormalMeasure (Set.Iio ξ)

/-- Pullback of a subset `A : Set Ω` along a dependent measure name `w`:
    `{ξ ∈ w.dom | A ∩ Iio ξ ∈ w(ξ)}`. -/
def pullback (w : DepMeasureName Ω) (A : Set Ω) : Set Ω :=
  {ξ : Ω | ∃ h : ξ ∈ w.dom, restrictTo A ξ ∈ (w.localM ξ h).U}

theorem pullback_sub_dom (w : DepMeasureName Ω) (A : Set Ω) :
    pullback w A ⊆ w.dom :=
  fun _ ⟨h, _⟩ => h

theorem mem_pullback_iff {w : DepMeasureName Ω} {A : Set Ω} {ξ : Ω} (h : ξ ∈ w.dom) :
    ξ ∈ pullback w A ↔ restrictTo A ξ ∈ (w.localM ξ h).U :=
  ⟨fun ⟨_, hA⟩ => hA, fun hA => ⟨h, hA⟩⟩

theorem pullback_univ (w : DepMeasureName Ω) : pullback w Set.univ = w.dom := by
  ext ξ
  constructor
  · exact fun ⟨h, _⟩ => h
  · intro h; exact ⟨h, Filter.univ_mem⟩

theorem pullback_empty (w : DepMeasureName Ω) : pullback w ∅ = ∅ := by
  ext ξ
  simp only [pullback, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  intro h
  exact (w.localM ξ h).U.empty_notMem

theorem pullback_mono (w : DepMeasureName Ω) {A B : Set Ω} (hAB : A ⊆ B) :
    pullback w A ⊆ pullback w B :=
  fun ξ ⟨h, hA⟩ => ⟨h, Filter.mem_of_superset hA (restrictTo_mono hAB ξ)⟩

theorem pullback_inter (w : DepMeasureName Ω) (A B : Set Ω) :
    pullback w (A ∩ B) = pullback w A ∩ pullback w B := by
  ext ξ
  constructor
  · rintro ⟨h, hAB⟩
    exact ⟨⟨h, Filter.mem_of_superset hAB Set.inter_subset_left⟩,
           ⟨h, Filter.mem_of_superset hAB Set.inter_subset_right⟩⟩
  · rintro ⟨⟨h, hA⟩, ⟨_, hB⟩⟩
    exact ⟨h, (w.localM ξ h).U.inter_mem hA hB⟩

theorem pullback_compl_inter_dom (w : DepMeasureName Ω) (A : Set Ω) :
    pullback w Aᶜ ∩ w.dom = (pullback w A)ᶜ ∩ w.dom := by
  ext ξ
  constructor
  · rintro ⟨⟨h, hAc⟩, _⟩
    refine ⟨fun ⟨_, hA⟩ => ?_, h⟩
    exact (Ultrafilter.compl_mem_iff_notMem.mp hAc) hA
  · rintro ⟨hnA, h⟩
    refine ⟨⟨h, ?_⟩, h⟩
    rw [restrictTo_compl, Ultrafilter.compl_mem_iff_notMem]
    exact fun hA => hnA ⟨h, hA⟩

/-- Underlying filter of the decoded measure `W = {A | pullback w A ∈ U.U}`. -/
def decodeFilter (U : NormalMeasure Ω) (w : DepMeasureName Ω) (hdom : w.dom ∈ U.U) :
    Filter Ω where
  sets := {A : Set Ω | pullback w A ∈ U.U}
  univ_sets := by
    change pullback w Set.univ ∈ U.U
    rw [pullback_univ]
    exact hdom
  sets_of_superset := fun hA hAB => Filter.mem_of_superset hA (pullback_mono w hAB)
  inter_sets := fun hA hB => by
    change pullback w (_ ∩ _) ∈ U.U
    rw [pullback_inter]
    exact U.U.inter_mem hA hB

theorem decodeFilter_compl_iff (U : NormalMeasure Ω) (w : DepMeasureName Ω) (hdom : w.dom ∈ U.U)
    (A : Set Ω) :
    Aᶜ ∈ decodeFilter U w hdom ↔ A ∉ decodeFilter U w hdom := by
  change pullback w Aᶜ ∈ U.U ↔ pullback w A ∉ U.U
  constructor
  · intro hAc hA
    have hempty : pullback w (Aᶜ ∩ A) ∈ U.U := by
      rw [pullback_inter]; exact U.U.inter_mem hAc hA
    rw [Set.compl_inter_self, pullback_empty] at hempty
    exact U.U.empty_notMem hempty
  · intro hnA
    have hc : (pullback w A)ᶜ ∈ U.U := Ultrafilter.compl_mem_iff_notMem.mpr hnA
    have hinter : (pullback w A)ᶜ ∩ w.dom ∈ U.U := U.U.inter_mem hc hdom
    rw [← pullback_compl_inter_dom w A] at hinter
    exact Filter.mem_of_superset hinter Set.inter_subset_left

/-- **Theorem (Decoded Normal Measure)**: Every dependent measure name `w` with `w.dom ∈ U.U`
    decodes to a genuine `NormalMeasure Ω` via `A ∈ W ↔ {ξ ∈ w.dom | A ∩ Iio ξ ∈ w(ξ)} ∈ U`. -/
noncomputable def decodeMeasure (U : NormalMeasure Ω) (w : DepMeasureName Ω)
    (hdom : w.dom ∈ U.U) : NormalMeasure Ω where
  U := Ultrafilter.ofComplNotMemIff (decodeFilter U w hdom)
    (fun s => by rw [decodeFilter_compl_iff U w hdom s, not_not])
  tail := fun a => by
    change pullback w (Set.Ioi a) ∈ U.U
    have hsub : w.dom ∩ Set.Ioi a ⊆ pullback w (Set.Ioi a) := by
      rintro ξ ⟨hξ, haξ⟩
      refine ⟨hξ, ?_⟩
      have htail := (w.localM ξ hξ).tail ⟨a, haξ⟩
      exact Filter.mem_of_superset htail (fun x hx => hx)
    exact Filter.mem_of_superset (U.U.inter_mem hdom (U.tail a)) hsub
  countable := fun H hH => by
    change pullback w (⋂ n, H n) ∈ U.U
    have hI : (⋂ n, pullback w (H n)) ∈ U.U := U.countable (fun n => pullback w (H n)) hH
    have hsub : w.dom ∩ (⋂ n, pullback w (H n)) ⊆ pullback w (⋂ n, H n) := by
      rintro ξ ⟨hξ, hmem⟩
      refine ⟨hξ, ?_⟩
      rw [restrictTo_iInter]
      refine (w.localM ξ hξ).countable (fun n => restrictTo (H n) ξ) (fun n => ?_)
      exact (mem_pullback_iff hξ).mp (Set.mem_iInter.mp hmem n)
    exact Filter.mem_of_superset (U.U.inter_mem hdom hI) hsub
  diag := fun H hH => by
    change pullback w {x | ∀ a < x, x ∈ H a} ∈ U.U
    have hD : {ξ | ∀ a < ξ, ξ ∈ pullback w (H a)} ∈ U.U :=
      U.diag (fun a => pullback w (H a)) hH
    have hsub : w.dom ∩ {ξ | ∀ a < ξ, ξ ∈ pullback w (H a)} ⊆
        pullback w {x | ∀ a < x, x ∈ H a} := by
      rintro ξ ⟨hξ, hξD⟩
      refine ⟨hξ, ?_⟩
      have hloc : ∀ a : Set.Iio ξ, restrictTo (H a.1) ξ ∈ (w.localM ξ hξ).U :=
        fun a => (mem_pullback_iff hξ).mp (hξD a.1 a.2)
      have hdiag := (w.localM ξ hξ).diag (fun a : Set.Iio ξ => restrictTo (H a.1) ξ) hloc
      refine Filter.mem_of_superset hdiag (fun x hx => ?_)
      intro a hax
      exact hx ⟨a, hax.trans x.2⟩ hax
    exact Filter.mem_of_superset (U.U.inter_mem hdom hD) hsub

theorem mem_decodeMeasure_iff (U : NormalMeasure Ω) (w : DepMeasureName Ω)
    (hdom : w.dom ∈ U.U) (A : Set Ω) :
    A ∈ (decodeMeasure U w hdom).U ↔ pullback w A ∈ U.U := Iff.rfl

/-- Exact Mitchell-order representation witness: `W` is represented in `Ult(·, U)` by `w`. -/
def RepresentedBy (W U : NormalMeasure Ω) (w : DepMeasureName Ω) : Prop :=
  w.dom ∈ U.U ∧ ∀ A : Set Ω, A ∈ W.U ↔ pullback w A ∈ U.U

/-- The exact Mitchell order on `NormalMeasure Ω`: `W ◁ U`. -/
def MitchellLT (W U : NormalMeasure Ω) : Prop :=
  ∃ w : DepMeasureName Ω, RepresentedBy W U w

theorem representedBy_iff_decode (W U : NormalMeasure Ω) (w : DepMeasureName Ω) :
    RepresentedBy W U w ↔ ∃ hdom : w.dom ∈ U.U, W.U = (decodeMeasure U w hdom).U := by
  constructor
  · rintro ⟨hdom, hiff⟩
    refine ⟨hdom, ?_⟩
    ext A
    exact hiff A
  · rintro ⟨hdom, heq⟩
    refine ⟨hdom, fun A => ?_⟩
    rw [heq]
    rfl

theorem decodeMeasure_mitchellLT (U : NormalMeasure Ω) (w : DepMeasureName Ω)
    (hdom : w.dom ∈ U.U) :
    MitchellLT (decodeMeasure U w hdom) U :=
  ⟨w, hdom, fun _ => Iff.rfl⟩

/-- **Characterization of Mitchell predecessors** (REPORT §V M2):
    `U` has a Mitchell predecessor `W ◁ U` iff `U` concentrates on points `ξ` carrying
    a normal measure on `Set.Iio ξ`. -/
theorem exists_mitchellLT_iff_concentrates_on_measurables (U : NormalMeasure Ω) :
    (∃ W : NormalMeasure Ω, MitchellLT W U) ↔
      {ξ : Ω | Nonempty (NormalMeasure (Set.Iio ξ))} ∈ U.U := by
  constructor
  · rintro ⟨W, w, hdom, _⟩
    exact Filter.mem_of_superset hdom (fun ξ hξ => ⟨w.localM ξ hξ⟩)
  · intro hmeas
    let w : DepMeasureName Ω :=
      { dom := {ξ : Ω | Nonempty (NormalMeasure (Set.Iio ξ))}
        localM := fun _ h => Classical.choice h }
    exact ⟨decodeMeasure U w hmeas, decodeMeasure_mitchellLT U w hmeas⟩

/-- **Irreflexivity of the Mitchell order** (`¬ U ◁ U`) on any well-ordered `(Ω, <)`,
    proved directly by well-founded diagonalization on `Ω`. -/
theorem mitchellLT_irrefl [WellFoundedLT Ω] (U : NormalMeasure Ω) : ¬ MitchellLT U U := by
  rintro ⟨w, hdom, hrep⟩
  let F : ∀ ξ : Ω, (∀ y : Ω, y < ξ → Prop) → Prop := fun ξ rec =>
    ∃ h : ξ ∈ w.dom, {x : Set.Iio ξ | rec x.1 x.2} ∉ (w.localM ξ h).U
  let P : Ω → Prop := (wellFounded_lt (α := Ω)).fix (C := fun _ => Prop) F
  have hP_eq : ∀ ξ : Ω, P ξ ↔ ∃ h : ξ ∈ w.dom, {x : Set.Iio ξ | P x.1} ∉ (w.localM ξ h).U := by
    intro ξ
    have hfix : P ξ = F ξ (fun y _ => P y) := WellFounded.fix_eq (wellFounded_lt (α := Ω)) F ξ
    rw [hfix]
  let A : Set Ω := {ξ | P ξ}
  have hdiag_dom : ∀ ξ ∈ w.dom, ξ ∈ A ↔ ξ ∉ pullback w A := by
    intro ξ hξ
    change P ξ ↔ ξ ∉ pullback w A
    rw [hP_eq ξ, mem_pullback_iff hξ]
    exact ⟨fun ⟨_, hnot⟩ => hnot, fun hnot => ⟨hξ, hnot⟩⟩
  by_cases hA : A ∈ U.U
  · have hpA : pullback w A ∈ U.U := (hrep A).mp hA
    obtain ⟨ξ, ⟨hξA, hξp⟩, hξd⟩ :=
      U.U.nonempty_of_mem (U.U.inter_mem (U.U.inter_mem hA hpA) hdom)
    exact (hdiag_dom ξ hξd).mp hξA hξp
  · have hAc : Aᶜ ∈ U.U := Ultrafilter.compl_mem_iff_notMem.mpr hA
    have hpA : pullback w A ∈ U.U := by
      refine Filter.mem_of_superset (U.U.inter_mem hAc hdom) ?_
      rintro ξ ⟨hξAc, hξd⟩
      by_contra hn
      exact hξAc ((hdiag_dom ξ hξd).mpr hn)
    exact hA ((hrep A).mpr hpA)

end DependentMeasureNames

section CompositionAndWellFoundedness

/-- Transport a `NormalMeasure` along an order isomorphism `e : α ≃o β`. -/
noncomputable def transportNormalMeasure {α β : Type u} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (M : NormalMeasure α) : NormalMeasure β where
  U := Ultrafilter.ofComplNotMemIff
    { sets := {B : Set β | e ⁻¹' B ∈ M.U}
      univ_sets := Filter.univ_mem
      sets_of_superset := fun hA hAB => Filter.mem_of_superset hA (Set.preimage_mono hAB)
      inter_sets := fun hA hB => M.U.inter_mem hA hB }
    (fun B => by
      change e ⁻¹' Bᶜ ∉ M.U ↔ e ⁻¹' B ∈ M.U
      rw [Set.preimage_compl, Ultrafilter.compl_mem_iff_notMem, not_not])
  tail := fun b => by
    change e ⁻¹' Set.Ioi b ∈ M.U
    have heq : e ⁻¹' Set.Ioi b = Set.Ioi (e.symm b) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_Ioi]
      exact ⟨fun h => by simpa using e.symm.lt_iff_lt.mpr h,
             fun h => by simpa using e.lt_iff_lt.mpr h⟩
    rw [heq]
    exact M.tail (e.symm b)
  countable := fun H hH => by
    change e ⁻¹' (⋂ n, H n) ∈ M.U
    rw [Set.preimage_iInter]
    exact M.countable (fun n => e ⁻¹' H n) hH
  diag := fun H hH => by
    change e ⁻¹' {y | ∀ b < y, y ∈ H b} ∈ M.U
    have hD := M.diag (fun a => e ⁻¹' H (e a)) (fun a => hH (e a))
    refine Filter.mem_of_superset hD (fun a ha b hb => ?_)
    have hlt : e.symm b < a := by simpa using e.symm.lt_iff_lt.mpr hb
    have hmem := ha (e.symm b) hlt
    simpa using hmem

theorem mem_transportNormalMeasure_iff {α β : Type u} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (M : NormalMeasure α) (B : Set β) :
    B ∈ (transportNormalMeasure e M).U ↔ e ⁻¹' B ∈ M.U := Iff.rfl

/-- Canonical order isomorphism `Set.Iio x.1 ≃o Set.Iio x` for `x : Set.Iio ξ`. -/
def iioSubIso {Ω : Type u} [LinearOrder Ω] {ξ : Ω} (x : Set.Iio ξ) :
    Set.Iio x.1 ≃o Set.Iio x where
  toFun y := ⟨⟨y.1, y.2.trans x.2⟩, y.2⟩
  invFun z := ⟨z.1.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Canonical order isomorphism `Set.Iio (e.symm y) ≃o Set.Iio y` induced by `e : α ≃o β`. -/
def iioOrderIso {α β : Type u} [LinearOrder α] [LinearOrder β] (e : α ≃o β) (y : β) :
    Set.Iio (e.symm y) ≃o Set.Iio y where
  toFun x := ⟨e x.1, by simpa using e.lt_iff_lt.mpr x.2⟩
  invFun z := ⟨e.symm z.1, e.symm.lt_iff_lt.mpr z.2⟩
  left_inv x := by ext; simp
  right_inv z := by ext; simp
  map_rel_iff' := by intro a b; exact e.le_iff_le

/-- Transport a `DepMeasureName` along an order isomorphism `e : α ≃o β`. -/
noncomputable def transportDepName {α β : Type u} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (w : DepMeasureName α) : DepMeasureName β where
  dom := e.symm ⁻¹' w.dom
  localM y hy := transportNormalMeasure (iioOrderIso e y) (w.localM (e.symm y) hy)

theorem pullback_transportDepName {α β : Type u} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (w : DepMeasureName α) (B : Set β) :
    e ⁻¹' pullback (transportDepName e w) B = pullback w (e ⁻¹' B) := by
  have hmem_y : ∀ y : β, y ∈ pullback (transportDepName e w) B ↔
      e.symm y ∈ pullback w (e ⁻¹' B) := by
    intro y
    constructor
    · rintro ⟨hy, hmem⟩
      refine ⟨hy, ?_⟩
      change restrictTo B y ∈ (transportNormalMeasure (iioOrderIso e y) (w.localM (e.symm y) hy)).U at hmem
      rw [mem_transportNormalMeasure_iff] at hmem
      exact Filter.mem_of_superset hmem (fun x hx => hx)
    · rintro ⟨hy, hmem⟩
      refine ⟨hy, ?_⟩
      change restrictTo B y ∈ (transportNormalMeasure (iioOrderIso e y) (w.localM (e.symm y) hy)).U
      rw [mem_transportNormalMeasure_iff]
      exact Filter.mem_of_superset hmem (fun x hx => hx)
  ext a
  change e a ∈ pullback (transportDepName e w) B ↔ a ∈ pullback w (e ⁻¹' B)
  rw [hmem_y (e a), e.symm_apply_apply]

theorem transport_mitchellLT {α β : Type u} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {W U : NormalMeasure α} (h : MitchellLT W U) :
    MitchellLT (transportNormalMeasure e W) (transportNormalMeasure e U) := by
  rcases h with ⟨w, hdom, hrep⟩
  refine ⟨transportDepName e w, ?_, fun B => ?_⟩
  · change e ⁻¹' (e.symm ⁻¹' w.dom) ∈ U.U
    have heq : e ⁻¹' (e.symm ⁻¹' w.dom) = w.dom := by ext a; simp
    rw [heq]; exact hdom
  · rw [mem_transportNormalMeasure_iff, mem_transportNormalMeasure_iff,
      pullback_transportDepName, hrep (e ⁻¹' B)]

/-- Restrict a `DepMeasureName Ω` to `Set.Iio ξ`. -/
noncomputable def restrictDepName {Ω : Type u} [LinearOrder Ω]
    (w : DepMeasureName Ω) (ξ : Ω) : DepMeasureName (Set.Iio ξ) where
  dom := restrictTo w.dom ξ
  localM x hx := transportNormalMeasure (iioSubIso x) (w.localM x.1 hx)

theorem pullback_restrictDepName {Ω : Type u} [LinearOrder Ω]
    (w : DepMeasureName Ω) (ξ : Ω) (A : Set Ω) :
    pullback (restrictDepName w ξ) (restrictTo A ξ) = restrictTo (pullback w A) ξ := by
  ext x
  simp only [pullback, restrictDepName, restrictTo, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, hmem⟩
    refine ⟨hx, ?_⟩
    rw [mem_transportNormalMeasure_iff] at hmem
    exact hmem
  · rintro ⟨hx, hmem⟩
    refine ⟨hx, ?_⟩
    rw [mem_transportNormalMeasure_iff]
    exact hmem

/-- **Composition of dependent measure names**: if `w₁` represents `W₁` over `W₂` and `w₂`
    represents `W₂` over `W₃`, then `compDepName w₁ w₂` represents `W₁` over `W₃`. -/
noncomputable def compDepName {Ω : Type u} [LinearOrder Ω]
    (w₁ w₂ : DepMeasureName Ω) : DepMeasureName Ω where
  dom := pullback w₂ w₁.dom
  localM ξ h := decodeMeasure (w₂.localM ξ h.1) (restrictDepName w₁ ξ) h.2

theorem compDepName_dom {Ω : Type u} [LinearOrder Ω] (w₁ w₂ : DepMeasureName Ω) :
    (compDepName w₁ w₂).dom = pullback w₂ w₁.dom := rfl

theorem compDepName_localM_mitchellLT {Ω : Type u} [LinearOrder Ω]
    (w₁ w₂ : DepMeasureName Ω) (ξ : Ω) (h : ξ ∈ (compDepName w₁ w₂).dom) :
    MitchellLT ((compDepName w₁ w₂).localM ξ h) (w₂.localM ξ h.1) :=
  decodeMeasure_mitchellLT (w₂.localM ξ h.1) (restrictDepName w₁ ξ) h.2

theorem pullback_compDepName {Ω : Type u} [LinearOrder Ω]
    (w₁ w₂ : DepMeasureName Ω) (A : Set Ω) :
    pullback (compDepName w₁ w₂) A = pullback w₂ (pullback w₁ A) := by
  ext ξ
  constructor
  · rintro ⟨⟨h₂, h₁⟩, hmem⟩
    change pullback (restrictDepName w₁ ξ) (restrictTo A ξ) ∈ (w₂.localM ξ h₂).U at hmem
    rw [pullback_restrictDepName] at hmem
    exact ⟨h₂, hmem⟩
  · rintro ⟨h₂, hmem⟩
    have h₁ : restrictTo w₁.dom ξ ∈ (w₂.localM ξ h₂).U :=
      Filter.mem_of_superset hmem (restrictTo_mono (pullback_sub_dom w₁ A) ξ)
    refine ⟨⟨h₂, h₁⟩, ?_⟩
    change pullback (restrictDepName w₁ ξ) (restrictTo A ξ) ∈ (w₂.localM ξ h₂).U
    rw [pullback_restrictDepName]
    exact hmem

/-- **Transitivity of the Mitchell order** (`W₁ ◁ W₂ → W₂ ◁ W₃ → W₁ ◁ W₃`). -/
theorem mitchellLT_trans {Ω : Type u} [LinearOrder Ω] {W₁ W₂ W₃ : NormalMeasure Ω}
    (h₁₂ : MitchellLT W₁ W₂) (h₂₃ : MitchellLT W₂ W₃) :
    MitchellLT W₁ W₃ := by
  rcases h₁₂ with ⟨w₁, hdom₁, hrep₁⟩
  rcases h₂₃ with ⟨w₂, hdom₂, hrep₂⟩
  refine ⟨compDepName w₁ w₂, ?_, fun A => ?_⟩
  · rw [compDepName_dom]
    exact (hrep₂ w₁.dom).mp hdom₁
  · rw [pullback_compDepName, ← hrep₂ (pullback w₁ A), ← hrep₁ A]

/-- **Asymmetry of the Mitchell order** (`W ◁ U → ¬ U ◁ W`). -/
theorem mitchellLT_asymm {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {W U : NormalMeasure Ω} (h : MitchellLT W U) : ¬ MitchellLT U W :=
  fun h' => mitchellLT_irrefl W (mitchellLT_trans h h')

/-- Every infinite descending `MitchellLT`-chain on `Ω` reflects to an infinite descending
    `MitchellLT`-chain on `Set.Iio ξ` for some `ξ : Ω`. -/
theorem reflect_descending_mitchell_chain {Ω : Type u} [LinearOrder Ω]
    (U : ℕ → NormalMeasure Ω) (hdesc : ∀ n, MitchellLT (U (n + 1)) (U n)) :
    ∃ ξ : Ω, ∃ V : ℕ → NormalMeasure (Set.Iio ξ), ∀ n, MitchellLT (V (n + 1)) (V n) := by
  choose w hw using hdesc
  let chain : ℕ → DepMeasureName Ω :=
    Nat.rec (w 0) (fun n acc => compDepName (w (n + 1)) acc)
  have hrep : ∀ n, RepresentedBy (U (n + 1)) (U 0) (chain n) := by
    intro n
    induction n with
    | zero => exact hw 0
    | succ n ih =>
      refine ⟨?_, fun A => ?_⟩
      · change pullback (chain n) (w (n + 1)).dom ∈ (U 0).U
        exact (ih.2 _).mp (hw (n + 1)).1
      · change A ∈ (U (n + 2)).U ↔ pullback (compDepName (w (n + 1)) (chain n)) A ∈ (U 0).U
        rw [pullback_compDepName, ← ih.2 _, ← (hw (n + 1)).2 A]
  have hdomAll : (⋂ n, (chain n).dom) ∈ (U 0).U :=
    (U 0).countable (fun n => (chain n).dom) (fun n => (hrep n).1)
  obtain ⟨ξ, hξ⟩ := (U 0).U.nonempty_of_mem hdomAll
  have hξn : ∀ n, ξ ∈ (chain n).dom := Set.mem_iInter.mp hξ
  refine ⟨ξ, fun n => (chain n).localM ξ (hξn n), fun n => ?_⟩
  exact compDepName_localM_mitchellLT (w (n + 1)) (chain n) ξ (hξn (n + 1))

/-- **Well-foundedness of the Mitchell order** (`WellFounded MitchellLT`) on any well-ordered
    `(Ω, <)`, proved from countable completeness and `WellFoundedLT Ω` without ZFC set theory. -/
theorem mitchellLT_wellFounded {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] :
    WellFounded (MitchellLT (Ω := Ω)) := by
  have hno_iio : ∀ ξ : Ω, ¬ ∃ V : ℕ → NormalMeasure (Set.Iio ξ),
      ∀ n, MitchellLT (V (n + 1)) (V n) := by
    intro ξ
    refine (wellFounded_lt (α := Ω)).induction
      (C := fun ξ => ¬ ∃ V : ℕ → NormalMeasure (Set.Iio ξ), ∀ n, MitchellLT (V (n + 1)) (V n))
      ξ ?_
    rintro ξ ih ⟨V, hV⟩
    obtain ⟨η, W, hW⟩ := reflect_descending_mitchell_chain V hV
    refine ih η.1 η.2 ⟨fun n => transportNormalMeasure (iioSubIso η).symm (W n), fun n => ?_⟩
    exact transport_mitchellLT (iioSubIso η).symm (hW n)
  have hno_seq : ¬ ∃ U : ℕ → NormalMeasure Ω, ∀ n, MitchellLT (U (n + 1)) (U n) := by
    rintro ⟨U, hU⟩
    obtain ⟨ξ, V, hV⟩ := reflect_descending_mitchell_chain U hU
    exact hno_iio ξ ⟨V, hV⟩
  refine WellFounded.intro fun U₀ => ?_
  by_contra hnot
  have hstep : ∀ U : NormalMeasure Ω, ¬ Acc (MitchellLT (Ω := Ω)) U →
      ∃ V : NormalMeasure Ω, MitchellLT V U ∧ ¬ Acc (MitchellLT (Ω := Ω)) V := by
    intro U hU
    by_contra hall
    push Not at hall
    exact hU (Acc.intro U hall)
  let seq : ℕ → {U : NormalMeasure Ω // ¬ Acc (MitchellLT (Ω := Ω)) U} :=
    Nat.rec ⟨U₀, hnot⟩ fun _ p =>
      let hex := hstep p.1 p.2
      ⟨hex.choose, hex.choose_spec.2⟩
  refine hno_seq ⟨fun n => (seq n).1, fun n => ?_⟩
  exact (hstep (seq n).1 (seq n).2).choose_spec.1

end CompositionAndWellFoundedness

section ModelRelativeTestAlgebras

variable {Ω : Type u} [LinearOrder Ω]

/-- A Boolean test algebra `𝒜 ⊆ P(Ω)` (representing the subsets `P(κ) ∩ M` of a model `M`,
    or a finite/countable family of named subset tests). -/
structure TestAlgebra (Ω : Type u) where
  sets : Set (Set Ω)
  univ_mem : Set.univ ∈ sets
  compl_mem : ∀ {A : Set Ω}, A ∈ sets → Aᶜ ∈ sets
  inter_mem : ∀ {A B : Set Ω}, A ∈ sets → B ∈ sets → A ∩ B ∈ sets

namespace TestAlgebra

omit [LinearOrder Ω] in
theorem empty_mem (𝒜 : TestAlgebra Ω) : (∅ : Set Ω) ∈ 𝒜.sets := by
  simpa using 𝒜.compl_mem 𝒜.univ_mem

/-- The full powerset algebra `P(Ω)`. -/
def full (Ω : Type u) : TestAlgebra Ω where
  sets := Set.univ
  univ_mem := trivial
  compl_mem _ := trivial
  inter_mem _ _ := trivial

/-- The trivial two-element algebra `{∅, Set.univ}`. -/
def trivial (Ω : Type u) : TestAlgebra Ω where
  sets := {A | A = ∅ ∨ A = Set.univ}
  univ_mem := Or.inr rfl
  compl_mem := by
    rintro A (rfl | rfl)
    · exact Or.inr Set.compl_empty
    · exact Or.inl Set.compl_univ
  inter_mem := by
    rintro A B (rfl | rfl) (rfl | rfl)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.inter_empty _)
    · exact Or.inr (Set.inter_univ _)

/-- Closure of `𝒜` under pullback along a dependent measure name `w`. -/
def PullbackClosed (𝒜 : TestAlgebra Ω) (w : DepMeasureName Ω) : Prop :=
  ∀ A ∈ 𝒜.sets, pullback w A ∈ 𝒜.sets

/-- Two normal measures agree on `𝒜` (have identical traces on `𝒜`). -/
def MeasuresAgree (𝒜 : TestAlgebra Ω) (W₁ W₂ : NormalMeasure Ω) : Prop :=
  ∀ A ∈ 𝒜.sets, A ∈ W₁.U ↔ A ∈ W₂.U

/-- `𝒜` separates `W₁` and `W₂` (their traces differ on at least one `A ∈ 𝒜`). -/
def Separates (𝒜 : TestAlgebra Ω) (W₁ W₂ : NormalMeasure Ω) : Prop :=
  W₁.U ≠ W₂.U → ∃ A ∈ 𝒜.sets, ¬ (A ∈ W₁.U ↔ A ∈ W₂.U)

end TestAlgebra

/-- Model-relative Mitchell representation on a Boolean test algebra `𝒜`:
    `w` decodes `W` from `U` on every test in `𝒜`. -/
def RepresentedOn (𝒜 : TestAlgebra Ω) (W U : NormalMeasure Ω) (w : DepMeasureName Ω) : Prop :=
  w.dom ∈ U.U ∧ ∀ A ∈ 𝒜.sets, A ∈ W.U ↔ pullback w A ∈ U.U

/-- Model-relative Mitchell edge on `𝒜`: `W ◁_𝒜 U`. -/
def MitchellLTOn (𝒜 : TestAlgebra Ω) (W U : NormalMeasure Ω) : Prop :=
  ∃ w : DepMeasureName Ω, RepresentedOn 𝒜 W U w

theorem representedOn_of_representedBy (𝒜 : TestAlgebra Ω) {W U : NormalMeasure Ω}
    {w : DepMeasureName Ω} (h : RepresentedBy W U w) :
    RepresentedOn 𝒜 W U w :=
  ⟨h.1, fun A _ => h.2 A⟩

theorem mitchellLTOn_of_mitchellLT (𝒜 : TestAlgebra Ω) {W U : NormalMeasure Ω}
    (h : MitchellLT W U) :
    MitchellLTOn 𝒜 W U :=
  let ⟨w, hw⟩ := h; ⟨w, representedOn_of_representedBy 𝒜 hw⟩

theorem representedOn_full_iff (W U : NormalMeasure Ω) (w : DepMeasureName Ω) :
    RepresentedOn (TestAlgebra.full Ω) W U w ↔ RepresentedBy W U w :=
  ⟨fun ⟨hdom, h⟩ => ⟨hdom, fun A => h A trivial⟩,
   fun ⟨hdom, h⟩ => ⟨hdom, fun A _ => h A⟩⟩

theorem mitchellLTOn_full_iff (W U : NormalMeasure Ω) :
    MitchellLTOn (TestAlgebra.full Ω) W U ↔ MitchellLT W U := by
  simp only [MitchellLTOn, MitchellLT, representedOn_full_iff]

/-- **Sufficiency of a separating algebra**: if `𝒜` separates `W` from `decodeMeasure U w hdom`,
    then model-relative representation `RepresentedOn 𝒜 W U w` is equivalent to full
    `RepresentedBy W U w`. -/
theorem representedOn_iff_representedBy_of_separating (𝒜 : TestAlgebra Ω)
    (W U : NormalMeasure Ω) (w : DepMeasureName Ω) (hdom : w.dom ∈ U.U)
    (hsep : 𝒜.Separates W (decodeMeasure U w hdom)) :
    RepresentedOn 𝒜 W U w ↔ RepresentedBy W U w := by
  constructor
  · intro ⟨_, hA⟩
    refine ⟨hdom, ?_⟩
    have heq : W.U = (decodeMeasure U w hdom).U := by
      by_contra hne
      obtain ⟨A, hAset, hdiff⟩ := hsep hne
      exact hdiff (hA A hAset)
    intro A
    rw [heq]; rfl
  · exact representedOn_of_representedBy 𝒜

/-- **Exact refutation of insufficient algebras (REPORT §V M2)**:
    If two measures `W₁, W₂` have agreeing traces on `𝒜`, then `MitchellLTOn 𝒜` cannot
    distinguish `(W₁, U)` from `(W₂, U)`. In particular, if `W₁ ◁ U` and `¬ W₂ ◁ U`,
    the algebra `𝒜` fails to decide the Mitchell order. -/
theorem insufficient_algebra_cannot_decide (𝒜 : TestAlgebra Ω)
    {W₁ W₂ U : NormalMeasure Ω} (hagree : 𝒜.MeasuresAgree W₁ W₂) :
    MitchellLTOn 𝒜 W₁ U ↔ MitchellLTOn 𝒜 W₂ U := by
  constructor
  · rintro ⟨w, hdom, hrep⟩
    exact ⟨w, hdom, fun A hA => (hagree A hA).symm.trans (hrep A hA)⟩
  · rintro ⟨w, hdom, hrep⟩
    exact ⟨w, hdom, fun A hA => (hagree A hA).trans (hrep A hA)⟩

/-- **Unconditional failure on the trivial algebra**: whenever `U` concentrates on measurables
    (i.e. `∃ W, MitchellLT W U`), the trivial algebra `{∅, univ}` yields a **false self-edge**
    `MitchellLTOn (TestAlgebra.trivial Ω) U U`, even though `¬ MitchellLT U U`. -/
theorem trivial_algebra_false_self_edge [WellFoundedLT Ω] (U : NormalMeasure Ω)
    (hpred : ∃ W : NormalMeasure Ω, MitchellLT W U) :
    MitchellLTOn (TestAlgebra.trivial Ω) U U ∧ ¬ MitchellLT U U := by
  refine ⟨?_, mitchellLT_irrefl U⟩
  rcases hpred with ⟨W, hWU⟩
  have hagree : (TestAlgebra.trivial Ω).MeasuresAgree W U := by
    rintro A (rfl | rfl)
    · exact ⟨fun h => absurd h W.U.empty_notMem, fun h => absurd h U.U.empty_notMem⟩
    · exact ⟨fun _ => Filter.univ_mem, fun _ => Filter.univ_mem⟩
  exact (insufficient_algebra_cannot_decide (TestAlgebra.trivial Ω) hagree).mp
    (mitchellLTOn_of_mitchellLT (TestAlgebra.trivial Ω) hWU)

end ModelRelativeTestAlgebras

section RecursiveDiagramGrammar

variable {Ω : Type u} [LinearOrder Ω]

/-- **Recursive finite diagram grammar** (REPORT §V M2): Boolean combinations and dependent
    measure pullbacks `pull m e` over named atomic subsets `ι` and named dependent measures `μ`. -/
inductive TestExpr (ι μ : Type*) : Type _
  | atom (a : ι)
  | top
  | neg (e : TestExpr ι μ)
  | inter (e₁ e₂ : TestExpr ι μ)
  | pull (m : μ) (e : TestExpr ι μ)

/-- Semantic evaluation of `TestExpr ι μ` into `Set Ω`. -/
def evalExpr {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω) :
    TestExpr ι μ → Set Ω
  | .atom a => envSet a
  | .top => Set.univ
  | .neg e => (evalExpr envSet envDep e)ᶜ
  | .inter e₁ e₂ => evalExpr envSet envDep e₁ ∩ evalExpr envSet envDep e₂
  | .pull m e => pullback (envDep m) (evalExpr envSet envDep e)

@[simp] theorem evalExpr_atom {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (a : ι) : evalExpr envSet envDep (.atom a) = envSet a := rfl

@[simp] theorem evalExpr_top {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω) :
    evalExpr envSet envDep .top = Set.univ := rfl

@[simp] theorem evalExpr_neg {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (e : TestExpr ι μ) : evalExpr envSet envDep (.neg e) = (evalExpr envSet envDep e)ᶜ := rfl

@[simp] theorem evalExpr_inter {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (e₁ e₂ : TestExpr ι μ) :
    evalExpr envSet envDep (.inter e₁ e₂) =
      evalExpr envSet envDep e₁ ∩ evalExpr envSet envDep e₂ := rfl

@[simp] theorem evalExpr_pull {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (m : μ) (e : TestExpr ι μ) :
    evalExpr envSet envDep (.pull m e) = pullback (envDep m) (evalExpr envSet envDep e) := rfl

theorem evalExpr_pull_top {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (m : μ) :
    evalExpr envSet envDep (.pull m .top) = (envDep m).dom :=
  pullback_univ (envDep m)

theorem evalExpr_pull_inter {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (m : μ) (e₁ e₂ : TestExpr ι μ) :
    evalExpr envSet envDep (.pull m (.inter e₁ e₂)) =
      evalExpr envSet envDep (.inter (.pull m e₁) (.pull m e₂)) :=
  pullback_inter (envDep m) _ _

theorem evalExpr_pull_neg {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (m : μ) (e : TestExpr ι μ) :
    evalExpr envSet envDep (.pull m (.neg e)) ∩ (envDep m).dom =
      evalExpr envSet envDep (.neg (.pull m e)) ∩ (envDep m).dom :=
  pullback_compl_inter_dom (envDep m) _

theorem evalExpr_pull_comp {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (m₁ m₂ : μ) (e : TestExpr ι μ) :
    evalExpr envSet envDep (.pull m₂ (.pull m₁ e)) =
      pullback (compDepName (envDep m₁) (envDep m₂)) (evalExpr envSet envDep e) :=
  (pullback_compDepName (envDep m₁) (envDep m₂) _).symm

/-- The Boolean test algebra generated by `TestExpr ι μ` under `(envSet, envDep)`. -/
def generatedAlgebra {ι μ : Type*} (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω) :
    TestAlgebra Ω where
  sets := Set.range (evalExpr envSet envDep)
  univ_mem := ⟨.top, rfl⟩
  compl_mem := by rintro _ ⟨e, rfl⟩; exact ⟨.neg e, rfl⟩
  inter_mem := by rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩; exact ⟨.inter e₁ e₂, rfl⟩

/-- `generatedAlgebra` is automatically closed under pullback along every named dependent
    measure `envDep m`. -/
theorem generatedAlgebra_pullbackClosed {ι μ : Type*} (envSet : ι → Set Ω)
    (envDep : μ → DepMeasureName Ω) (m : μ) :
    (generatedAlgebra envSet envDep).PullbackClosed (envDep m) := by
  rintro _ ⟨e, rfl⟩
  exact ⟨.pull m e, rfl⟩

/-- Depth of a `TestExpr` (used to prove countability of `TestExpr ι μ`). -/
def TestExpr.depth {ι μ : Type*} : TestExpr ι μ → ℕ
  | .atom _ => 0
  | .top => 0
  | .neg e => e.depth + 1
  | .inter e₁ e₂ => max e₁.depth e₂.depth + 1
  | .pull _ e => e.depth + 1

/-- When the atomic test alphabet `ι` and dependent-measure alphabet `μ` are countable,
    the grammar `TestExpr ι μ` is countable (hence `generatedAlgebra` is a countable model's
    pullback-closed Boolean algebra). -/
theorem testExpr_countable {ι μ : Type*} [Countable ι] [Countable μ] :
    Countable (TestExpr ι μ) := by
  have hdepth : ∀ n : ℕ, Countable {e : TestExpr ι μ // e.depth ≤ n} := by
    intro n
    induction n with
    | zero =>
      let f : {e : TestExpr ι μ // e.depth ≤ 0} → Option ι := fun ⟨e, he⟩ =>
        match e with
        | .atom a => some a
        | .top => none
        | .neg e' => False.elim (by simp [TestExpr.depth] at he)
        | .inter _ _ => False.elim (by simp [TestExpr.depth] at he)
        | .pull _ _ => False.elim (by simp [TestExpr.depth] at he)
      refine Function.Injective.countable (f := f) ?_
      rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hfeq
      cases e₁ <;> cases e₂ <;> simp [TestExpr.depth] at h₁ h₂
      · simp [f] at hfeq; subst hfeq; rfl
      · simp [f] at hfeq
      · simp [f] at hfeq
      · rfl
    | succ n ih =>
      haveI := ih
      let S := {e : TestExpr ι μ // e.depth ≤ n}
      let T := Option (ι ⊕ S ⊕ (S × S) ⊕ (μ × S))
      let f : {e : TestExpr ι μ // e.depth ≤ n + 1} → T := fun ⟨e, he⟩ =>
        match e with
        | .top => none
        | .atom a => some (Sum.inl a)
        | .neg e' => some (Sum.inr (Sum.inl ⟨e', by simp [TestExpr.depth] at he; omega⟩))
        | .inter e₁ e₂ =>
            some (Sum.inr (Sum.inr (Sum.inl
              (⟨e₁, by simp [TestExpr.depth] at he; omega⟩,
               ⟨e₂, by simp [TestExpr.depth] at he; omega⟩))))
        | .pull m e' =>
            some (Sum.inr (Sum.inr (Sum.inr (m, ⟨e', by simp [TestExpr.depth] at he; omega⟩))))
      refine Function.Injective.countable (f := f) ?_
      rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hfeq
      cases e₁ <;> cases e₂ <;> dsimp only [f, T, S] at hfeq <;> simp_all
  haveI := hdepth
  let g : TestExpr ι μ → Σ n : ℕ, {e : TestExpr ι μ // e.depth ≤ n} :=
    fun e => ⟨e.depth, ⟨e, le_rfl⟩⟩
  refine Function.Injective.countable (f := g) ?_
  intro e₁ e₂ h
  have := congrArg (fun p => p.2.1) h
  exact this

theorem generatedAlgebra_countable {ι μ : Type*} [Countable ι] [Countable μ]
    (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω) :
    (generatedAlgebra envSet envDep).sets.Countable := by
  haveI : Countable (TestExpr ι μ) := testExpr_countable
  exact Set.countable_range (evalExpr envSet envDep)

end RecursiveDiagramGrammar

section DependentBinaryLiftsAndResponders

variable {Ω : Type u} [LinearOrder Ω]

/-- Pointwise lift of a binary/dependent relation `R : Ω → Ω → Prop` (e.g., a family of subsets
    indexed by lower seeds `ξ ↦ {η | R ξ η}`) to `PreUlt Ω`. -/
def PreUlt.binLift (M : NormalMeasure Ω) (R : Ω → Ω → Prop) (a b : PreUlt Ω) : Prop :=
  let N := max a.arity b.arity
  prodMem M N {xs | R (liftFn (le_max_left _ _) a.fn xs) (liftFn (le_max_right _ _) b.fn xs)}

theorem PreUlt.binLift_iff_at (M : NormalMeasure Ω) (R : Ω → Ω → Prop) (a b : PreUlt Ω)
    {N : ℕ} (ha : a.arity ≤ N) (hb : b.arity ≤ N) :
    PreUlt.binLift M R a b ↔
      prodMem M N {xs | R (liftFn ha a.fn xs) (liftFn hb b.fn xs)} := by
  let N₀ := max a.arity b.arity
  let M₀ := max N₀ N
  have hN₀ : N₀ ≤ M₀ := le_max_left _ _
  have hN : N ≤ M₀ := le_max_right _ _
  change prodMem M N₀ {xs | R (liftFn (le_max_left _ _) a.fn xs)
    (liftFn (le_max_right _ _) b.fn xs)} ↔ _
  rw [← prodMem_lift_iff M hN₀, ← prodMem_lift_iff M hN]
  rfl

theorem PreUlt.binLift_congr (M : NormalMeasure Ω) (R : Ω → Ω → Prop)
    {a₁ b₁ a₂ b₂ : PreUlt Ω}
    (ha : PreUlt.equiv M a₁ a₂) (hb : PreUlt.equiv M b₁ b₂) :
    PreUlt.binLift M R a₁ b₁ ↔ PreUlt.binLift M R a₂ b₂ := by
  let N := max (max a₁.arity b₁.arity) (max a₂.arity b₂.arity)
  have ha₁ : a₁.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hb₁ : b₁.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have ha₂ : a₂.arity ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hb₂ : b₂.arity ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hha := (PreUlt.equiv_iff_at M a₁ a₂ ha₁ ha₂).mp ha
  have hhb := (PreUlt.equiv_iff_at M b₁ b₂ hb₁ hb₂).mp hb
  rw [PreUlt.binLift_iff_at M R a₁ b₁ ha₁ hb₁, PreUlt.binLift_iff_at M R a₂ b₂ ha₂ hb₂]
  exact ⟨
    fun h => prodMem_mono M (fun _ hx => by
      change R (liftFn ha₂ a₂.fn _) (liftFn hb₂ b₂.fn _)
      rw [← hx.2.1, ← hx.2.2]; exact hx.1) (prodMem_inter M h (prodMem_inter M hha hhb)),
    fun h => prodMem_mono M (fun _ hx => by
      change R (liftFn ha₁ a₁.fn _) (liftFn hb₁ b₁.fn _)
      rw [hx.2.1, hx.2.2]; exact hx.1) (prodMem_inter M h (prodMem_inter M hha hhb))⟩

/-- Canonical lift of a binary/dependent predicate `R : Ω → Ω → Prop` to `IterUlt M`. -/
def BinLift (M : NormalMeasure Ω) (R : Ω → Ω → Prop) : IterUlt M → IterUlt M → Prop :=
  Quotient.lift₂ (PreUlt.binLift M R)
    (fun _ _ _ _ ha hb => propext (PreUlt.binLift_congr M R ha hb))

theorem binLift_mk_iff (M : NormalMeasure Ω) (R : Ω → Ω → Prop) (a b : PreUlt Ω) :
    BinLift M R (IterUlt.mk a) (IterUlt.mk b) ↔ PreUlt.binLift M R a b := Iff.rfl

/-- Every functorial shift embedding `shift M φ hφ` preserves and reflects `BinLift M R`. -/
theorem shift_binLift_iff (M : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (R : Ω → Ω → Prop) (x y : IterUlt M) :
    BinLift M R (shift M φ hφ x) (shift M φ hφ y) ↔ BinLift M R x y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  let N := max a.arity b.arity
  have ha : a.arity ≤ N := le_max_left _ _
  have hb : b.arity ≤ N := le_max_right _ _
  change PreUlt.binLift M R (PreUlt.shift φ hφ a) (PreUlt.shift φ hφ b) ↔ PreUlt.binLift M R a b
  rw [PreUlt.binLift_iff_at M R _ _ (hφ.monotone ha) (hφ.monotone hb),
      PreUlt.binLift_iff_at M R a b ha hb]
  let g : Fin N → Fin (φ N) := fun k => ⟨φ k.1, hφ k.2⟩
  have hg : StrictMono g := fun _ _ h => hφ h
  exact prodMem_preimage_strictMono M hg
    (S := {xs | R (liftFn ha a.fn xs) (liftFn hb b.fn xs)})

/-- Evaluation of `BinLift M R` on two ordered seeds `seed i < seed j` (`i < j`):
    `BinLift M R (seed i) (seed j)` holds iff `{ξ | {η | R ξ η} ∈ M.U} ∈ M.U`. -/
theorem binLift_seeds_of_lt (M : NormalMeasure Ω) (R : Ω → Ω → Prop) {i j : ℕ} (hij : i < j) :
    BinLift M R (seed (M := M) i) (seed (M := M) j) ↔
      {ξ : Ω | {η : Ω | R ξ η} ∈ M.U} ∈ M.U := by
  let a : PreUlt Ω := ⟨i + 1, fun xs => xs (Fin.last i)⟩
  let b : PreUlt Ω := ⟨j + 1, fun xs => xs (Fin.last j)⟩
  change PreUlt.binLift M R a b ↔ _
  have ha : a.arity ≤ j + 1 := Nat.succ_le_succ hij.le
  rw [PreUlt.binLift_iff_at M R a b ha le_rfl]
  let g : Fin 2 → Fin (j + 1) := fun k =>
    if k.1 = 0 then ⟨i, Nat.lt_succ_of_lt hij⟩ else ⟨j, Nat.lt_succ_self j⟩
  have hg : StrictMono g := by
    intro k₁ k₂ hk
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all [g]
  have hpre : prodMem M (j + 1) {xs | R (liftFn ha a.fn xs) (liftFn le_rfl b.fn xs)} ↔
      prodMem M 2 {ys | R (ys 0) (ys 1)} := by
    have hset : {xs : Fin (j + 1) → Ω | R (liftFn ha a.fn xs) (liftFn le_rfl b.fn xs)} =
        (fun xs : Fin (j + 1) → Ω => xs ∘ g) ⁻¹' {ys : Fin 2 → Ω | R (ys 0) (ys 1)} := by
      ext xs
      simp [liftFn, a, b, g, Fin.last]
    rw [hset]
    exact prodMem_preimage_strictMono M hg
  rw [hpre]
  change {ξ : Ω | {η : Ω | prodMem M 0 {zs : Fin 0 → Ω |
    R (Fin.cons (α := fun _ => Ω) ξ (Fin.cons (α := fun _ => Ω) η zs) 0)
      (Fin.cons (α := fun _ => Ω) ξ (Fin.cons (α := fun _ => Ω) η zs) 1)}} ∈ M.U} ∈ M.U ↔ _
  simp [prodMem]

/-- **Dependent-family pullback test at ordered seeds**: given a dependent family `F : Ω → Set Ω`
    and a dependent measure name `w : DepMeasureName Ω`, `depPullbackRel w F ξ η` tests whether
    `η ∈ pullback w (F ξ)`. Its binary lift at `(seed i, seed j)` (`i < j`) evaluates the
    exact iterated-seed pullback test `{ξ | pullback w (F ξ) ∈ M.U} ∈ M.U`. -/
def depPullbackRel (w : DepMeasureName Ω) (F : Ω → Set Ω) : Ω → Ω → Prop :=
  fun ξ η => η ∈ pullback w (F ξ)

theorem binLift_depPullback_seeds (M : NormalMeasure Ω) (w : DepMeasureName Ω) (F : Ω → Set Ω)
    {i j : ℕ} (hij : i < j) :
    BinLift M (depPullbackRel w F) (seed (M := M) i) (seed (M := M) j) ↔
      {ξ : Ω | pullback w (F ξ) ∈ M.U} ∈ M.U :=
  binLift_seeds_of_lt M (depPullbackRel w F) hij

/-- **Main Preservation Theorem (Finite Responders keep Dependent Names & Binary Lifts)**:
    For any `i : ℕ`, any finite set of diagram expressions `E : Finset (TestExpr ι μ)`,
    any finite set of binary/dependent relations `ℬ : Finset (Ω → Ω → Prop)`, and any finite
    `F` below `seed (i + 2)` in `IterUlt M`, there is an `EarlierReflect` responder
    `h : IterUlt M → IterUlt M` at `(seed i, seed (i+1), seed (i+2))` that preserves `<`,
    fixes `< seed i`, sends `seed (i+1)` to `seed i`, maps `F` below `seed (i+1)`, preserves `T`,
    AND simultaneously preserves and reflects:
    1. `MemLift M (evalExpr envSet envDep e) x` for every `e ∈ E` and `x ∈ F`, and
    2. `BinLift M R x y` for every `R ∈ ℬ` and `x, y ∈ F`. -/
theorem seed_window_preserves_testExpr_and_binLift [WellFoundedLT Ω] {ι μ : Type*}
    (M : NormalMeasure Ω) (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (i : ℕ) (E : Finset (TestExpr ι μ)) (ℬ : Finset (Ω → Ω → Prop))
    (F : Finset (IterUlt M)) (hF : ∀ x ∈ F, x < seed (M := M) (i + 2)) :
    ∃ h : IterUlt M → IterUlt M,
      (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, x < seed (M := M) i → h x = x) ∧
      (seed (M := M) (i + 1) ∈ F → h (seed (M := M) (i + 1)) = seed (M := M) i) ∧
      (∀ x ∈ F, h x < seed (M := M) (i + 1)) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
        (z < seed (M := M) (i + 2) ∧ T x y z) →
          (h z < seed (M := M) (i + 2) ∧ T (h x) (h y) (h z))) ∧
      (∀ e ∈ E, ∀ x ∈ F,
        MemLift M (evalExpr envSet envDep e) (h x) ↔ MemLift M (evalExpr envSet envDep e) x) ∧
      (∀ R ∈ ℬ, ∀ x ∈ F, ∀ y ∈ F,
        BinLift M R (h x) (h y) ↔ BinLift M R x y) := by
  classical
  have hrep : ∀ x ∈ F, ∃ f : (Fin (i + 2) → Ω) → Ω, x = IterUlt.mk (M := M) ⟨i + 2, f⟩ :=
    fun x hx => exists_arity_le_of_lt_seed M (hF x hx)
  let fx (x : IterUlt M) : (Fin (i + 2) → Ω) → Ω :=
    if hx : x ∈ F then (hrep x hx).choose else fun xs => xs (Fin.last (i + 1))
  have hfx_eq : ∀ x (hx : x ∈ F), x = IterUlt.mk (M := M) ⟨i + 2, fx x⟩ := by
    intro x hx; dsimp only [fx]; rw [dif_pos hx]; exact (hrep x hx).choose_spec
  have hrep_i : ∀ x : IterUlt M, x < seed (M := M) i →
      ∃ g : (Fin i → Ω) → Ω, x = IterUlt.mk (M := M) ⟨i, g⟩ :=
    fun _ hx => exists_arity_le_of_lt_seed M hx
  let gx (x : IterUlt M) : (Fin i → Ω) → Ω :=
    if hx : x < seed (M := M) i then (hrep_i x hx).choose else fun _ =>
      (nonempty_of_normalMeasure M).some
  have hgx_eq : ∀ x (hx : x < seed (M := M) i), x = IterUlt.mk (M := M) ⟨i, gx x⟩ := by
    intro x hx; dsimp only [gx]; rw [dif_pos hx]; exact (hrep_i x hx).choose_spec
  have hG_ord : prodMem M (i + 2) {xs | ∀ x ∈ F, ∀ y ∈ F, x < y → fx x xs < fx y xs} := by
    refine prodMem_biInter_finset M F (fun x hx => prodMem_biInter_finset M F (fun y hy => ?_))
    by_cases hxy : x < y
    · have hlt : IterUlt.mk (M := M) ⟨i + 2, fx x⟩ < IterUlt.mk (M := M) ⟨i + 2, fx y⟩ := by
        rw [← hfx_eq x hx, ← hfx_eq y hy]; exact hxy
      exact prodMem_mono M (fun _ hxs _ => hxs)
        ((PreUlt.lt_iff_at M ⟨i + 2, fx x⟩ ⟨i + 2, fx y⟩ le_rfl le_rfl).mp hlt)
    · exact prodMem_mono M (fun _ _ h => absurd h hxy) (prodMem_univ M (i + 2))
  have hG_fix : prodMem M (i + 2) {xs | ∀ x ∈ F, x < seed (M := M) i →
      fx x xs = liftFn (by omega : i ≤ i + 2) (gx x) xs} := by
    refine prodMem_biInter_finset M F (fun x hx => ?_)
    by_cases hxi : x < seed (M := M) i
    · have heq : PreUlt.equiv M ⟨i + 2, fx x⟩ ⟨i, gx x⟩ :=
        (IterUlt.mk_eq_iff (M := M) ⟨i + 2, fx x⟩ ⟨i, gx x⟩).mp
          ((hfx_eq x hx).symm.trans (hgx_eq x hxi))
      exact prodMem_mono M (fun _ hxs _ => hxs)
        ((PreUlt.equiv_iff_at M ⟨i + 2, fx x⟩ ⟨i, gx x⟩ le_rfl (show i ≤ i + 2 by omega)).mp heq)
    · exact prodMem_mono M (fun _ _ h => absurd h hxi) (prodMem_univ M (i + 2))
  have hG_b : prodMem M (i + 2) {xs | seed (M := M) (i + 1) ∈ F →
      fx (seed (M := M) (i + 1)) xs = xs (Fin.last (i + 1))} := by
    by_cases hbF : seed (M := M) (i + 1) ∈ F
    · have heq : PreUlt.equiv M ⟨i + 2, fx (seed (M := M) (i + 1))⟩
          ⟨i + 2, fun xs => xs (Fin.last (i + 1))⟩ :=
        (IterUlt.mk_eq_iff (M := M) _ _).mp (hfx_eq _ hbF).symm
      exact prodMem_mono M (fun _ hxs _ => hxs)
        ((PreUlt.equiv_iff_at M ⟨i + 2, fx (seed (M := M) (i + 1))⟩
          ⟨i + 2, fun xs => xs (Fin.last (i + 1))⟩ le_rfl le_rfl).mp heq)
    · exact prodMem_mono M (fun _ _ h => absurd h hbF) (prodMem_univ M (i + 2))
  have hG_T : prodMem M (i + 2) {xs | ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
      T x y z → T (fx x xs) (fx y xs) (fx z xs)} := by
    refine prodMem_biInter_finset M F (fun x hx =>
      prodMem_biInter_finset M F (fun y hy =>
        prodMem_biInter_finset M F (fun z hz => ?_)))
    by_cases hT : T x y z
    · have hTu : PreUlt.relT M ⟨i + 2, fx x⟩ ⟨i + 2, fx y⟩ ⟨i + 2, fx z⟩ := by
        rw [← T_ult_mk_iff, ← hfx_eq x hx, ← hfx_eq y hy, ← hfx_eq z hz]
        exact (T_ult_iff_T M x y z).mpr hT
      exact prodMem_mono M (fun _ hxs _ => hxs)
        ((PreUlt.relT_iff_at M ⟨i + 2, fx x⟩ ⟨i + 2, fx y⟩ ⟨i + 2, fx z⟩ le_rfl le_rfl le_rfl).mp hTu)
    · exact prodMem_mono M (fun _ _ h => absurd h hT) (prodMem_univ M (i + 2))
  have hG_mem : prodMem M (i + 2) {xs | ∀ e ∈ E, ∀ x ∈ F,
      fx x xs ∈ evalExpr envSet envDep e ↔ MemLift M (evalExpr envSet envDep e) x} := by
    refine prodMem_biInter_finset M E (fun e _ => prodMem_biInter_finset M F (fun x hx => ?_))
    by_cases hAx : MemLift M (evalExpr envSet envDep e) x
    · have h' : prodMem M (i + 2) {xs | fx x xs ∈ evalExpr envSet envDep e} := by
        change PreUlt.memLift M (evalExpr envSet envDep e) ⟨i + 2, fx x⟩
        rw [← memLift_mk_iff, ← hfx_eq x hx]; exact hAx
      exact prodMem_mono M (fun _ hxs => ⟨fun _ => hAx, fun _ => hxs⟩) h'
    · have hnot : ¬ prodMem M (i + 2) {xs | fx x xs ∈ evalExpr envSet envDep e} := by
        change ¬ PreUlt.memLift M (evalExpr envSet envDep e) ⟨i + 2, fx x⟩
        rw [← memLift_mk_iff, ← hfx_eq x hx]; exact hAx
      exact prodMem_mono M (fun _ hxs => ⟨fun h => absurd h hxs, fun h => absurd h hAx⟩)
        ((prodMem_compl_iff M).mpr hnot)
  have hG_bin : prodMem M (i + 2) {xs | ∀ R ∈ ℬ, ∀ x ∈ F, ∀ y ∈ F,
      R (fx x xs) (fx y xs) ↔ BinLift M R x y} := by
    refine prodMem_biInter_finset M ℬ (fun R _ =>
      prodMem_biInter_finset M F (fun x hx => prodMem_biInter_finset M F (fun y hy => ?_)))
    by_cases hRxy : BinLift M R x y
    · have h' : prodMem M (i + 2) {xs | R (fx x xs) (fx y xs)} := by
        have hbl : PreUlt.binLift M R ⟨i + 2, fx x⟩ ⟨i + 2, fx y⟩ := by
          rw [← binLift_mk_iff, ← hfx_eq x hx, ← hfx_eq y hy]; exact hRxy
        exact (PreUlt.binLift_iff_at M R ⟨i + 2, fx x⟩ ⟨i + 2, fx y⟩ le_rfl le_rfl).mp hbl
      exact prodMem_mono M (fun _ hxs => ⟨fun _ => hRxy, fun _ => hxs⟩) h'
    · have hnot : ¬ prodMem M (i + 2) {xs | R (fx x xs) (fx y xs)} := by
        intro hmem
        apply hRxy
        rw [hfx_eq x hx, hfx_eq y hy, binLift_mk_iff]
        exact (PreUlt.binLift_iff_at M R ⟨i + 2, fx x⟩ ⟨i + 2, fx y⟩ le_rfl le_rfl).mpr hmem
      exact prodMem_mono M (fun _ hxs => ⟨fun h => absurd h hxs, fun h => absurd h hRxy⟩)
        ((prodMem_compl_iff M).mpr hnot)
  let Good : Set (Fin (i + 2) → Ω) :=
    {xs | ∀ x ∈ F, ∀ y ∈ F, x < y → fx x xs < fx y xs} ∩
    {xs | ∀ x ∈ F, x < seed (M := M) i → fx x xs = liftFn (by omega : i ≤ i + 2) (gx x) xs} ∩
    {xs | seed (M := M) (i + 1) ∈ F → fx (seed (M := M) (i + 1)) xs = xs (Fin.last (i + 1))} ∩
    {xs | ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z → T (fx x xs) (fx y xs) (fx z xs)} ∩
    {xs | ∀ e ∈ E, ∀ x ∈ F,
      fx x xs ∈ evalExpr envSet envDep e ↔ MemLift M (evalExpr envSet envDep e) x} ∩
    {xs | ∀ R ∈ ℬ, ∀ x ∈ F, ∀ y ∈ F, R (fx x xs) (fx y xs) ↔ BinLift M R x y}
  have hGood : prodMem M (i + 2) Good :=
    prodMem_inter M (prodMem_inter M (prodMem_inter M (prodMem_inter M
      (prodMem_inter M hG_ord hG_fix) hG_b) hG_T) hG_mem) hG_bin
  have hGood2 : prodMem M i {p | {u | {v | append2 p u v ∈ Good} ∈ M.U} ∈ M.U} :=
    (prodMem_append2 M i Good).mp hGood
  let P (p : Fin i → Ω) : Prop := ∃ u : Ω, {v | append2 p u v ∈ Good} ∈ M.U
  have hP : prodMem M i {p | P p} :=
    prodMem_mono M (fun p hp => let ⟨u, hu⟩ := M.U.nonempty_of_mem hp; ⟨u, hu⟩) hGood2
  let u₀ (p : Fin i → Ω) : Ω :=
    if hp : P p then hp.choose else (nonempty_of_normalMeasure M).some
  let init (q : Fin (i + 1) → Ω) : Fin i → Ω := fun k => q (Fin.castLE (Nat.le_succ i) k)
  let emb (q : Fin (i + 1) → Ω) : Fin (i + 2) → Ω :=
    append2 (init q) (u₀ (init q)) (q (Fin.last i))
  have hEmbGood : prodMem M (i + 1) {q | emb q ∈ Good} := by
    rw [prodMem_append1 M i]
    refine prodMem_mono M (fun p hp => ?_) hP
    have hspec : {v | append2 p (u₀ p) v ∈ Good} ∈ M.U := by
      have hp' : P p := hp; dsimp only [u₀]; rw [dif_pos hp']; exact hp'.choose_spec
    refine Filter.mem_of_superset hspec (fun v hv => ?_)
    have hinit : init (append1 p v) = p := by funext k; exact append1_castLE p v k
    have hlast : append1 p v (Fin.last i) = v := append1_last p v
    change append2 (init (append1 p v)) (u₀ (init (append1 p v))) (append1 p v (Fin.last i)) ∈ Good
    rw [hinit, hlast]; exact hv
  let h : IterUlt M → IterUlt M := fun x => IterUlt.mk ⟨i + 1, fun q => fx x (emb q)⟩
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    change PreUlt.lt M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i + 1, fun q => fx y (emb q)⟩
    rw [PreUlt.lt_iff_at M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i + 1, fun q => fx y (emb q)⟩ le_rfl le_rfl]
    exact prodMem_mono M (fun q hq => hq.1.1.1.1.1 x hx y hy hxy) hEmbGood
  · intro x hx hxi
    have hGoal : IterUlt.mk (M := M) ⟨i + 1, fun q => fx x (emb q)⟩ =
        IterUlt.mk (M := M) ⟨i, gx x⟩ := by
      apply Quotient.sound
      change PreUlt.equiv M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i, gx x⟩
      rw [PreUlt.equiv_iff_at M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i, gx x⟩ le_rfl (Nat.le_succ i)]
      refine prodMem_mono M (fun q hq => ?_) hEmbGood
      change fx x (emb q) = gx x (init q)
      rw [hq.1.1.1.1.2 x hx hxi]
      change gx x (fun k => emb q (Fin.castLE (by omega) k)) = gx x (init q)
      congr 1; funext k; exact append2_castLE (init q) (u₀ (init q)) (q (Fin.last i)) k
    exact hGoal.trans (hgx_eq x hxi).symm
  · intro hbF
    apply Quotient.sound
    change PreUlt.equiv M ⟨i + 1, fun q => fx (seed (M := M) (i + 1)) (emb q)⟩
      ⟨i + 1, fun q => q (Fin.last i)⟩
    rw [PreUlt.equiv_iff_at M ⟨i + 1, fun q => fx (seed (M := M) (i + 1)) (emb q)⟩
      ⟨i + 1, fun q => q (Fin.last i)⟩ le_rfl le_rfl]
    refine prodMem_mono M (fun q hq => ?_) hEmbGood
    change fx (seed (M := M) (i + 1)) (emb q) = q (Fin.last i)
    rw [hq.1.1.1.2 hbF]
    exact append2_last (init q) (u₀ (init q)) (q (Fin.last i))
  · intro x _
    exact arity_le_lt_seed M (fun q => fx x (emb q))
  · intro x hx y hy z hz hold
    refine ⟨(arity_le_lt_seed M (fun q => fx z (emb q))).trans
      (seed_strictMono M (Nat.lt_succ_self (i + 1))), ?_⟩
    rw [← T_ult_iff_T M]
    change PreUlt.relT M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i + 1, fun q => fx y (emb q)⟩
      ⟨i + 1, fun q => fx z (emb q)⟩
    rw [PreUlt.relT_iff_at M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i + 1, fun q => fx y (emb q)⟩
      ⟨i + 1, fun q => fx z (emb q)⟩ le_rfl le_rfl le_rfl]
    exact prodMem_mono M (fun q hq => hq.1.1.2 x hx y hy z hz hold.2) hEmbGood
  · intro e he x hx
    change prodMem M (i + 1) {q | fx x (emb q) ∈ evalExpr envSet envDep e} ↔
      MemLift M (evalExpr envSet envDep e) x
    constructor
    · intro hmem
      obtain ⟨q, hq⟩ := prodMem_nonempty M (prodMem_inter M hmem hEmbGood)
      exact (hq.2.1.2 e he x hx).mp hq.1
    · intro hAx
      exact prodMem_mono M (fun q hq => (hq.1.2 e he x hx).mpr hAx) hEmbGood
  · intro R hR x hx y hy
    change PreUlt.binLift M R ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i + 1, fun q => fx y (emb q)⟩ ↔
      BinLift M R x y
    rw [PreUlt.binLift_iff_at M R ⟨i + 1, fun q => fx x (emb q)⟩
      ⟨i + 1, fun q => fx y (emb q)⟩ le_rfl le_rfl]
    constructor
    · intro hmem
      obtain ⟨q, hq⟩ := prodMem_nonempty M (prodMem_inter M hmem hEmbGood)
      exact (hq.2.2 R hR x hx y hy).mp hq.1
    · intro hRxy
      exact prodMem_mono M (fun q hq => (hq.2 R hR x hx y hy).mpr hRxy) hEmbGood

/-- Functorial shift embeddings simultaneously preserve `<`, `T`, all `TestExpr` lifts,
    and all `BinLift` dependent predicates. -/
theorem shift_preserves_testExpr_and_binLift [WellFoundedLT Ω] {ι μ : Type*}
    (M : NormalMeasure Ω) (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    (∀ x y : IterUlt M, shift M φ hφ x < shift M φ hφ y ↔ x < y) ∧
    (∀ a b c : IterUlt M, T (shift M φ hφ a) (shift M φ hφ b) (shift M φ hφ c) ↔ T a b c) ∧
    (∀ e : TestExpr ι μ, ∀ x : IterUlt M,
      MemLift M (evalExpr envSet envDep e) (shift M φ hφ x) ↔
        MemLift M (evalExpr envSet envDep e) x) ∧
    (∀ R : Ω → Ω → Prop, ∀ x y : IterUlt M,
      BinLift M R (shift M φ hφ x) (shift M φ hφ y) ↔ BinLift M R x y) :=
  ⟨shift_lt_iff M φ hφ,
   shift_T_iff M φ hφ,
   fun e x => shift_memLift_iff M φ hφ (evalExpr envSet envDep e) x,
   fun R x y => shift_binLift_iff M φ hφ R x y⟩

end DependentBinaryLiftsAndResponders

section MitchellDecisionAndRepresentation

variable {Ω : Type u} [LinearOrder Ω]

/-- **Seed-level Mitchell-order equivalence**: `RepresentedBy W U w` holds iff `w.dom ∈ U.U` and
    at every seed `i : ℕ`, `MemLift W A (seed i) ↔ MemLift U (pullback w A) (seed i)` for all `A`. -/
theorem representedBy_iff_seed_tests (W U : NormalMeasure Ω) (w : DepMeasureName Ω) (i : ℕ) :
    RepresentedBy W U w ↔
      w.dom ∈ U.U ∧ ∀ A : Set Ω,
        MemLift W A (seed (M := W) i) ↔ MemLift U (pullback w A) (seed (M := U) i) := by
  simp only [RepresentedBy, memLift_seed]

/-- **Exact finite-name decision dichotomy for a pair of measures `(W, U)` and candidate name `w`**:
    Given `W, U : NormalMeasure Ω` and a dependent measure name `w` with `w.dom ∈ U.U`:
    - Either `RepresentedBy W U w` (hence `MitchellLT W U`, and every `TestExpr` agrees between
      `W` at `seed i` and `U` at `pullback w` at `seed i`, preserved by all shift maps and
      finite `EarlierReflect` responders),
    - Or `¬ RepresentedBy W U w`, in which case there is a **single** named subset `A : Set Ω`
      witnessing disagreement at every seed `i`:
      `MemLift W A (seed i) ∧ ¬ MemLift U (pullback w A) (seed i)`. -/
theorem mitchell_pair_decision (W U : NormalMeasure Ω) (w : DepMeasureName Ω)
    (hdom : w.dom ∈ U.U) :
    RepresentedBy W U w ∨
      ∃ A : Set Ω, ∀ i : ℕ,
        MemLift W A (seed (M := W) i) ∧ ¬ MemLift U (pullback w A) (seed (M := U) i) := by
  by_cases hrep : RepresentedBy W U w
  · exact Or.inl hrep
  · right
    have hne : W.U ≠ (decodeMeasure U w hdom).U := by
      intro heq
      exact hrep ((representedBy_iff_decode W U w).mpr ⟨hdom, heq⟩)
    obtain ⟨A, hA⟩ := exists_separating_subset_test W (decodeMeasure U w hdom) hne
    refine ⟨A, fun i => ?_⟩
    have ⟨h1, h2⟩ := hA i
    refine ⟨h1, fun hU => h2 ?_⟩
    rw [memLift_seed] at hU ⊢
    exact hU

/-- **Countable-model representation theorem (REPORT §V M2)**:
    Given countable alphabets `ι, μ`, an interpretation `(envSet, envDep)` generating a countable
    pullback-closed Boolean test algebra `𝒜 = generatedAlgebra envSet envDep`, a normal measure
    `U : NormalMeasure Ω`, and a named dependent measure `m : μ` with `(envDep m).dom ∈ U.U`:
    1. `𝒜.sets` is countable and `𝒜.PullbackClosed (envDep m)`.
    2. There is a genuine normal measure `W := decodeMeasure U (envDep m) hdom` with `MitchellLT W U`.
    3. For every expression `e : TestExpr ι μ` and every seed `i : ℕ`,
       `MemLift W (evalExpr e) (seed i) ↔ MemLift U (evalExpr (.pull m e)) (seed i)`.
    4. Every shift comparison map `shift U φ hφ` preserves `MemLift U (evalExpr (.pull m e))`.
    5. For every finite `E : Finset (TestExpr ι μ)` and finite `F` below `seed (i + 2)`,
       there is a finite `EarlierReflect` responder `h` on `IterUlt U` preserving `<`, `T`, and
       `MemLift U (evalExpr e)` for all `e ∈ E` (including `.pull m e`). -/
theorem countable_model_representation [WellFoundedLT Ω] {ι μ : Type*} [Countable ι] [Countable μ]
    (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (U : NormalMeasure Ω) (m : μ) (hdom : (envDep m).dom ∈ U.U) :
    let 𝒜 := generatedAlgebra envSet envDep
    let W := decodeMeasure U (envDep m) hdom
    𝒜.sets.Countable ∧
    𝒜.PullbackClosed (envDep m) ∧
    MitchellLT W U ∧
    (∀ e : TestExpr ι μ, ∀ i : ℕ,
      MemLift W (evalExpr envSet envDep e) (seed (M := W) i) ↔
        MemLift U (evalExpr envSet envDep (.pull m e)) (seed (M := U) i)) ∧
    (∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (e : TestExpr ι μ) (x : IterUlt U),
      MemLift U (evalExpr envSet envDep (.pull m e)) (shift U φ hφ x) ↔
        MemLift U (evalExpr envSet envDep (.pull m e)) x) ∧
    (∀ (i : ℕ) (E : Finset (TestExpr ι μ)) (F : Finset (IterUlt U)),
      (∀ x ∈ F, x < seed (M := U) (i + 2)) →
      ∃ h : IterUlt U → IterUlt U,
        (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
        (∀ x ∈ F, x < seed (M := U) i → h x = x) ∧
        (seed (M := U) (i + 1) ∈ F → h (seed (M := U) (i + 1)) = seed (M := U) i) ∧
        (∀ x ∈ F, h x < seed (M := U) (i + 1)) ∧
        (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
          (z < seed (M := U) (i + 2) ∧ T x y z) →
            (h z < seed (M := U) (i + 2) ∧ T (h x) (h y) (h z))) ∧
        (∀ e ∈ E, ∀ x ∈ F,
          MemLift U (evalExpr envSet envDep e) (h x) ↔
            MemLift U (evalExpr envSet envDep e) x)) := by
  refine ⟨generatedAlgebra_countable envSet envDep,
          generatedAlgebra_pullbackClosed envSet envDep m,
          decodeMeasure_mitchellLT U (envDep m) hdom,
          fun e i => by
            rw [memLift_seed, memLift_seed, evalExpr_pull, mem_decodeMeasure_iff],
          fun φ hφ e x => shift_memLift_iff U φ hφ _ x,
          fun i E F hF => ?_⟩
  obtain ⟨h, h1, h2, h3, h4, h5, h6, _⟩ :=
    seed_window_preserves_testExpr_and_binLift U envSet envDep i E ∅ F hF
  exact ⟨h, h1, h2, h3, h4, h5, h6⟩

end MitchellDecisionAndRepresentation

#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.decodeMeasure
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.exists_mitchellLT_iff_concentrates_on_measurables
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.mitchellLT_irrefl
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.mitchellLT_trans
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.mitchellLT_asymm
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.mitchellLT_wellFounded
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.representedOn_iff_representedBy_of_separating
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.insufficient_algebra_cannot_decide
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.trivial_algebra_false_self_edge
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.evalExpr_pull_comp
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.generatedAlgebra_countable
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.binLift_depPullback_seeds
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.seed_window_preserves_testExpr_and_binLift
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.shift_preserves_testExpr_and_binLift
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.mitchell_pair_decision
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.countable_model_representation

end LogicUnity.CrossRepo.MeasureDependentMitchell
