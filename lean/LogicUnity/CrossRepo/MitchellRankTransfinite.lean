import LogicUnity.CrossRepo.MitchellLength
import LogicUnity.CrossRepo.RoadmapAudit3

/-! The transfinite Mitchell rank is read off by sets of points.

`MeasureDependentMitchell.finite_depth` gives sets `D n` with `D n ∈ U ↔ depth n U`: a normal
measure `U` has a chain of `n` Mitchell predecessors exactly when it concentrates on `D n`.
This module carries that through the ordinals.

* `Dord α`: the points `x` such that for every `β < α` some normal measure on the order below
  `x` concentrates on `Dord β`.  `Dord 0` is everything, `Dord (α+1)` is the set of points
  carrying a measure that concentrates on `Dord α` (`Dord_succ`), `Dord n = D n` (`Dord_nat`).
* `Deep α U`: for every `β < α` some Mitchell predecessor `W ◁ U` has `Deep β W`.
* `Complete α`: every normal measure on `Ω` is closed under intersections of families indexed
  by the ordinals below `α`.  It holds when there are countably many ordinals below `α`
  (`complete_of_countable`), and, for a well-order `Ω`, for every `α` below the order type of
  `Ω` (`complete_of_lt_type`, from normality).
* `dord_mem_iff_deep`: **`Complete α → (Dord α ∈ U ↔ Deep α U)`.**

For a well-order `Ω` the Mitchell order is well-founded (`mitchellLT_wf`, from
`MitchellLength.mitchell_length`), with rank `o U`, and `Deep α U ↔ α ≤ o U`
(`deep_iff_le_rank`).  So:

* `le_rank_iff`: for `α` below the order type of `Ω`, **`α ≤ o U ↔ Dord α ∈ U`**;
* `rank_eq_iff`: for `α + 1` below the order type of `Ω`,
  **`o U = α ↔ Dord α ∈ U ∧ Dord (α+1) ∉ U`**.

The Mitchell rank of a normal measure, as long as it is below the order type of the order it
lives on, is therefore decided by which of the sets `Dord α` the measure contains. -/

namespace LogicUnity.CrossRepo.MitchellRankTransfinite

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell
open LogicUnity.CrossRepo.MitchellLength (Ult1 mitchell_length)

universe u

variable {Ω : Type u} [LinearOrder Ω]

/-! ### The sets `Dord α` -/

/-- The points of Mitchell height at least `α`: for every `β < α` some normal measure on the
order below the point concentrates on the points of height at least `β`. -/
noncomputable def Dord (α : Ordinal.{u}) : Set Ω :=
  Ordinal.lt_wf.fix (C := fun _ => Set Ω)
    (fun α rec => {x | ∀ β (h : β < α), ∃ N : NormalMeasure (Set.Iio x),
      restrictTo (rec β h) x ∈ N.U}) α

theorem Dord_eq (α : Ordinal.{u}) :
    (Dord α : Set Ω) =
      {x | ∀ β < α, ∃ N : NormalMeasure (Set.Iio x), restrictTo (Dord β) x ∈ N.U} := by
  unfold Dord
  rw [WellFounded.fix_eq]

theorem mem_Dord {α : Ordinal.{u}} {x : Ω} :
    x ∈ Dord α ↔ ∀ β < α, ∃ N : NormalMeasure (Set.Iio x), restrictTo (Dord β) x ∈ N.U := by
  rw [Dord_eq]
  rfl

theorem Dord_anti {α β : Ordinal.{u}} (h : α ≤ β) : (Dord β : Set Ω) ⊆ Dord α :=
  fun _ hx => mem_Dord.2 fun γ hγ => mem_Dord.1 hx γ (hγ.trans_le h)

theorem Dord_zero : (Dord 0 : Set Ω) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  exact mem_Dord.2 fun β hβ => absurd hβ (not_lt.2 bot_le)

theorem restrictTo_mono {A B : Set Ω} (h : A ⊆ B) (x : Ω) : restrictTo A x ⊆ restrictTo B x :=
  fun _ hy => h hy

/-- At a successor: the points carrying a normal measure that concentrates on `Dord α`. -/
theorem Dord_succ (α : Ordinal.{u}) :
    (Dord (α + 1) : Set Ω) = {x | ∃ N : NormalMeasure (Set.Iio x), restrictTo (Dord α) x ∈ N.U} := by
  ext x
  constructor
  · intro hx
    exact mem_Dord.1 hx α (lt_add_one α)
  · rintro ⟨N, hN⟩
    refine mem_Dord.2 fun β hβ => ⟨N, ?_⟩
    exact Filter.mem_of_superset hN
      (restrictTo_mono (Dord_anti (Order.lt_add_one_iff.1 hβ)) x)

/-- On the natural numbers `Dord` is the finite-depth family `D`. -/
theorem Dord_nat : ∀ n : ℕ, (Dord (n : Ordinal.{u}) : Set Ω) = D n
  | 0 => by
    rw [Nat.cast_zero, Dord_zero]
    rfl
  | n + 1 => by
    rw [Nat.cast_succ, Dord_succ, Dord_nat n]
    rfl

/-! ### Chains of Mitchell predecessors -/

/-- `U` has Mitchell predecessors of every depth below `α`. -/
noncomputable def Deep (α : Ordinal.{u}) : NormalMeasure Ω → Prop :=
  Ordinal.lt_wf.fix (C := fun _ => NormalMeasure Ω → Prop)
    (fun α rec U => ∀ β (h : β < α), ∃ W, MitchellLT W U ∧ rec β h W) α

theorem deep_def (α : Ordinal.{u}) (U : NormalMeasure Ω) :
    Deep α U ↔ ∀ β < α, ∃ W, MitchellLT W U ∧ Deep β W := by
  unfold Deep
  rw [WellFounded.fix_eq]

/-! ### Completeness -/

/-- Every normal measure on `Ω` is closed under intersections indexed by the ordinals below
`α`. -/
def Complete (Ω : Type u) [LinearOrder Ω] (α : Ordinal.{u}) : Prop :=
  ∀ (U : NormalMeasure Ω) (H : Ordinal.{u} → Set Ω), (∀ β < α, H β ∈ U.U) →
    {x | ∀ β < α, x ∈ H β} ∈ U.U

theorem Complete.mono {α β : Ordinal.{u}} (hc : Complete Ω α) (h : β ≤ α) : Complete Ω β := by
  classical
  intro U H hH
  have := hc U (fun γ => if γ < β then H γ else Set.univ) fun γ _ => by
    by_cases hγ : γ < β
    · simp only [hγ, if_true]
      exact hH γ hγ
    · simp only [hγ, if_false]
      exact Filter.univ_mem
  refine Filter.mem_of_superset this fun x hx γ hγ => ?_
  have h1 := hx γ (hγ.trans_le h)
  simp only [hγ, if_true] at h1
  exact h1

/-- Countably many indices: by the countable completeness of a normal measure. -/
theorem complete_of_countable {α : Ordinal.{u}} (hα : (Set.Iio α).Countable) : Complete Ω α := by
  intro U H hH
  rcases (Set.Iio α).eq_empty_or_nonempty with he | hne
  · refine Filter.mem_of_superset Filter.univ_mem fun x _ β hβ => ?_
    have : β ∈ Set.Iio α := hβ
    rw [he] at this
    exact absurd this (Set.notMem_empty β)
  · obtain ⟨f, hf⟩ := hα.exists_eq_range hne
    have hmem : ∀ n, f n < α := fun n => by
      have : f n ∈ Set.Iio α := hf ▸ Set.mem_range_self n
      exact this
    have := U.countable (fun n => H (f n)) fun n => hH (f n) (hmem n)
    refine Filter.mem_of_superset this fun x hx β hβ => ?_
    have hβ' : β ∈ Set.range f := hf ▸ (show β ∈ Set.Iio α from hβ)
    obtain ⟨n, rfl⟩ := hβ'
    exact Set.mem_iInter.1 hx n

/-- Below the order type of a well-order `Ω`: by normality. -/
theorem complete_of_lt_type [WellFoundedLT Ω] {α : Ordinal.{u}}
    (hα : α < Ordinal.type (α := Ω) (· < ·)) : Complete Ω α := by
  classical
  intro U H hH
  obtain ⟨y, hy⟩ := Ordinal.typein_surj (α := Ω) (· < ·) hα
  let G : Ω → Set Ω := fun a => if a < y then H (Ordinal.typein (α := Ω) (· < ·) a) else Set.univ
  have hG : ∀ a, G a ∈ U.U := by
    intro a
    by_cases ha : a < y
    · simp only [G, ha, if_true]
      refine hH _ ?_
      rw [← hy]
      exact (Ordinal.typein_lt_typein (α := Ω) (· < ·)).2 ha
    · simp only [G, ha, if_false]
      exact Filter.univ_mem
  refine Filter.mem_of_superset (U.U.inter_mem (U.diag G hG) (U.tail y)) ?_
  rintro x ⟨hx, yx⟩ β hβ
  obtain ⟨b, hb⟩ := Ordinal.typein_surj (α := Ω) (· < ·) (hβ.trans hα)
  have by' : b < y := by
    refine (Ordinal.typein_lt_typein (α := Ω) (· < ·)).1 ?_
    rw [hb, hy]
    exact hβ
  have := hx b (by'.trans yx)
  simp only [G, by', if_true, hb] at this
  exact this

/-! ### The main equivalence -/

/-- **A normal measure concentrates on `Dord α` exactly when it has Mitchell predecessors of
every depth below `α`**, for every `α` at which normal measures on `Ω` are complete. -/
theorem dord_mem_iff_deep : ∀ α : Ordinal.{u}, Complete Ω α →
    ∀ U : NormalMeasure Ω, (Dord α ∈ U.U ↔ Deep α U) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hc U
    constructor
    · intro h
      rw [deep_def]
      intro β hβ
      let w : DepMeasureName Ω :=
        ⟨Dord α, fun x hx => Classical.choose (mem_Dord.1 hx β hβ)⟩
      refine ⟨decodeMeasure U w h, decodeMeasure_mitchellLT U w h,
        (ih β hβ (hc.mono hβ.le) _).1 ?_⟩
      rw [mem_decodeMeasure_iff]
      exact Filter.mem_of_superset h fun x hx =>
        ⟨hx, Classical.choose_spec (mem_Dord.1 hx β hβ)⟩
    · intro h
      rw [Dord_eq]
      refine hc U (fun β => {x | ∃ N : NormalMeasure (Set.Iio x), restrictTo (Dord β) x ∈ N.U})
        fun β hβ => ?_
      obtain ⟨W, ⟨w, _, rep⟩, hw⟩ := (deep_def α U).1 h β hβ
      exact Filter.mem_of_superset ((rep _).mp ((ih β hβ (hc.mono hβ.le) W).2 hw))
        fun x hx => ⟨w.localM x hx.1, hx.2⟩

/-! ### The rank of the Mitchell order -/

section Rank

variable [WellFoundedLT Ω]

/-- The Mitchell order on the normal measures of a well-order is well-founded. -/
theorem mitchellLT_wf : WellFounded (fun W U : NormalMeasure Ω => MitchellLT W U) :=
  Subrelation.wf (r := InvImage (· < ·)
      (fun U : NormalMeasure Ω => Ordinal.type (α := Ult1 U) (· < ·)))
    (fun {_ _} h => mitchell_length h) (InvImage.wf _ Ordinal.lt_wf)

/-- The Mitchell rank of a normal measure. -/
noncomputable def o (U : NormalMeasure Ω) : Ordinal.{u} := (mitchellLT_wf.apply U).rank

theorem o_lt_of_mitchellLT {W U : NormalMeasure Ω} (h : MitchellLT W U) : o W < o U :=
  (mitchellLT_wf.apply U).rank_lt_of_rel h

/-- Below the rank of `U` there is a predecessor of at least that rank. -/
theorem exists_pred_of_lt_rank {β : Ordinal.{u}} {U : NormalMeasure Ω} (h : β < o U) :
    ∃ W, MitchellLT W U ∧ β ≤ o W := by
  by_contra no
  have all : ∀ W, MitchellLT W U → o W < β := fun W hW =>
    not_le.1 fun le => no ⟨W, hW, le⟩
  have : o U ≤ β := by
    unfold o
    rw [(mitchellLT_wf.apply U).rank_eq]
    exact Ordinal.iSup_le fun W => Order.succ_le_of_lt (all W.1 W.2)
  exact (not_lt.2 this) h

/-- **`Deep α U` says that the Mitchell rank of `U` is at least `α`.** -/
theorem deep_iff_le_rank : ∀ (α : Ordinal.{u}) (U : NormalMeasure Ω), Deep α U ↔ α ≤ o U := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro U
    rw [deep_def]
    constructor
    · intro h
      by_contra lt
      obtain ⟨W, hW, hd⟩ := h (o U) (not_le.1 lt)
      exact (o_lt_of_mitchellLT hW).not_ge ((ih (o U) (not_le.1 lt) W).1 hd)
    · intro h β hβ
      obtain ⟨W, hW, le⟩ := exists_pred_of_lt_rank (hβ.trans_le h)
      exact ⟨W, hW, (ih β hβ W).2 le⟩

/-- **The Mitchell rank is read off by the sets `Dord α`**, at every `α` where normal measures
are complete. -/
theorem le_rank_iff_of_complete {α : Ordinal.{u}} (hc : Complete Ω α) (U : NormalMeasure Ω) :
    α ≤ o U ↔ Dord α ∈ U.U :=
  ((dord_mem_iff_deep α hc U).trans (deep_iff_le_rank α U)).symm

/-- For every `α` below the order type of `Ω`: `α ≤ o U ↔ Dord α ∈ U`. -/
theorem le_rank_iff {α : Ordinal.{u}} (hα : α < Ordinal.type (α := Ω) (· < ·))
    (U : NormalMeasure Ω) : α ≤ o U ↔ Dord α ∈ U.U :=
  le_rank_iff_of_complete (complete_of_lt_type hα) U

/-- **The exact rank**: `o U = α` iff `U` contains `Dord α` and not `Dord (α+1)`, when `α + 1`
is below the order type of `Ω`. -/
theorem rank_eq_iff {α : Ordinal.{u}} (hα : α + 1 < Ordinal.type (α := Ω) (· < ·))
    (U : NormalMeasure Ω) : o U = α ↔ Dord α ∈ U.U ∧ Dord (α + 1) ∉ U.U := by
  rw [← le_rank_iff ((lt_add_one α).trans hα) U, ← le_rank_iff hα U]
  constructor
  · intro e
    exact ⟨e.ge, fun h => (lt_add_one α).not_ge (h.trans_eq e)⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Order.lt_add_one_iff.1 (not_le.1 h2)) h1

/-- The finite case: `n ≤ o U ↔ D n ∈ U`, with the earlier family `D`. -/
theorem nat_le_rank_iff (n : ℕ) (U : NormalMeasure Ω) : (n : Ordinal.{u}) ≤ o U ↔ D n ∈ U.U := by
  have hc : (Set.Iio (n : Ordinal.{u})).Countable :=
    (Set.countable_range (Nat.cast : ℕ → Ordinal.{u})).mono fun x hx => by
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (lt_trans hx (Ordinal.natCast_lt_omega0 n))
      exact ⟨m, hm.symm⟩
  rw [le_rank_iff_of_complete (complete_of_countable hc) U, Dord_nat]

end Rank

end LogicUnity.CrossRepo.MitchellRankTransfinite

#print axioms LogicUnity.CrossRepo.MitchellRankTransfinite.dord_mem_iff_deep
#print axioms LogicUnity.CrossRepo.MitchellRankTransfinite.complete_of_lt_type
#print axioms LogicUnity.CrossRepo.MitchellRankTransfinite.mitchellLT_wf
#print axioms LogicUnity.CrossRepo.MitchellRankTransfinite.deep_iff_le_rank
#print axioms LogicUnity.CrossRepo.MitchellRankTransfinite.le_rank_iff
#print axioms LogicUnity.CrossRepo.MitchellRankTransfinite.rank_eq_iff
#print axioms LogicUnity.CrossRepo.MitchellRankTransfinite.nat_le_rank_iff
