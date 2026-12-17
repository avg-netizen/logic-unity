import LogicUnity.CrossRepo.SubtleOmegaMeasurable
import LogicUnity.CrossRepo.SubtleIneffable

/-! Measurable cardinals carry normal measures.

`CompleteMeasure Ω`: a nonprincipal ultrafilter on the well-order `Ω`, closed under
intersections indexed by initial segments `Iic a` and under countable intersections.
`normal_of_complete`: the pushforward along the least unbounded function modulo `U` is a
normal measure (functions modulo `U` are well-founded by countable completeness; a
regressive function composed with the least unbounded one is bounded, hence constant on a
measure-one set by completeness).

`IsMeasurableCard κ`: ℵ₀ < κ and a κ-complete nonprincipal ultrafilter on the ordinals
below κ.  `ranked_of_measurable`: **if a measurable cardinal exists, every valid pattern
has a rank** (and Qi's evaluator is total). -/

namespace LogicUnity.CrossRepo.SubtleOmega

universe u

structure CompleteMeasure (Ω : Type u) [LinearOrder Ω] where
  U : Ultrafilter Ω
  single : ∀ a : Ω, ({a} : Set Ω) ∉ U
  segment : ∀ (a : Ω) (H : Ω → Set Ω), (∀ b ≤ a, H b ∈ U) → {x | ∀ b ≤ a, x ∈ H b} ∈ U
  countable : ∀ H : ℕ → Set Ω, (∀ n, H n ∈ U) → (⋂ n, H n) ∈ U

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

namespace CompleteMeasure

variable (M : CompleteMeasure Ω)

theorem tail (a : Ω) : Set.Ioi a ∈ M.U := by
  apply Filter.mem_of_superset (M.segment a (fun b => {b}ᶜ)
    fun b _ => Ultrafilter.compl_mem_iff_notMem.mpr (M.single b))
  intro x hx
  by_contra h
  exact hx x (le_of_not_gt h) rfl

/-- Comparison of functions modulo `U`. -/
def LtU (f g : Ω → Ω) : Prop := {x | f x < g x} ∈ M.U

theorem ltU_wf : WellFounded M.LtU := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨fs, hfs⟩ => ?_⟩
  obtain ⟨x, hx⟩ := M.U.nonempty_of_mem (M.countable _ hfs)
  have dec : ∀ n, fs (n + 1) x < fs n x := fun n => Set.mem_iInter.mp hx n
  have wf : WellFounded (· < · : Ω → Ω → Prop) := wellFounded_lt
  rw [wellFounded_iff_isEmpty_descending_chain] at wf
  exact wf.false ⟨fun n => fs n x, dec⟩

def Unb (f : Ω → Ω) : Prop := ∀ a, {x | a < f x} ∈ M.U

/-- The least unbounded function modulo `U`. -/
noncomputable def least : Ω → Ω := M.ltU_wf.min {f | M.Unb f} ⟨id, fun a => M.tail a⟩

theorem least_unb : M.Unb M.least := by
  have := M.ltU_wf.min_mem {f | M.Unb f} ⟨id, fun a => M.tail a⟩
  exact this

theorem least_min {g : Ω → Ω} (h : M.Unb g) : ¬ M.LtU g M.least := by
  unfold least; exact M.ltU_wf.not_lt_min _ h

/-- **The pushforward along the least unbounded function is normal.** -/
noncomputable def normal : NormalMeasure Ω where
  U := M.U.map M.least
  tail a := Ultrafilter.mem_map.mpr (M.least_unb a)
  countable H hH := by
    rw [Ultrafilter.mem_map, Set.preimage_iInter]
    exact M.countable _ fun n => Ultrafilter.mem_map.mp (hH n)
  diag H hH := by
    classical
    by_contra hΔ
    have hc := Ultrafilter.compl_mem_iff_notMem.mpr hΔ
    rw [Ultrafilter.mem_map] at hc
    let g : Ω → Ω := fun y => if h : ∃ a < y, y ∉ H a then Classical.choose h else y
    have gspec : ∀ y, y ∈ {x | ∀ a < x, x ∈ H a}ᶜ → g y < y ∧ y ∉ H (g y) := by
      intro y hy
      have h : ∃ a < y, y ∉ H a := by
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hy
        obtain ⟨a, ha, hn⟩ := hy
        exact ⟨a, ha, hn⟩
      simp only [g, dif_pos h]
      exact Classical.choose_spec h
    have lt : M.LtU (g ∘ M.least) M.least :=
      Filter.mem_of_superset hc fun x hx => (gspec _ hx).1
    have nb : ¬ M.Unb (g ∘ M.least) := fun h => M.least_min h lt
    simp only [Unb, not_forall] at nb
    obtain ⟨a0, ha0⟩ := nb
    have B : {x | g (M.least x) ≤ a0} ∈ M.U := by
      apply Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr ha0)
      intro x hx
      simpa using hx
    obtain ⟨v, -, Fv⟩ : ∃ v ≤ a0, {x | g (M.least x) = v} ∈ M.U := by
      by_contra no
      push Not at no
      have E := M.segment a0 (fun v => {x | g (M.least x) = v}ᶜ)
        fun v hv => Ultrafilter.compl_mem_iff_notMem.mpr (no v hv)
      obtain ⟨x, hB, hE⟩ := M.U.nonempty_of_mem (M.U.inter_mem B E)
      exact hE _ hB rfl
    have hv := Ultrafilter.mem_map.mp (hH v)
    obtain ⟨x, ⟨⟨h1, h2⟩, h3⟩⟩ := M.U.nonempty_of_mem (M.U.inter_mem (M.U.inter_mem Fv hc) hv)
    have := (gspec _ h2).2
    simp only [Set.mem_setOf_eq] at h1
    rw [h1] at this
    exact this h3

end CompleteMeasure

open LogicUnity.TrackA LogicUnity.TrackA.Raw in
open RawBLPWellFormed RawMacroLeaves in
theorem ranked_of_complete (M : CompleteMeasure Ω) : ∀ P : Pat, Valid P → Ranked P :=
  ranked_of_normalMeasure M.normal

/-! ### Measurable cardinals -/

open Cardinal SubtleReflection

/-- κ is measurable: ℵ₀ < κ and there is a κ-complete nonprincipal ultrafilter on the
ordinals below κ. -/
def IsMeasurableCard (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∃ U : Ultrafilter (Pt κ), (∀ a : Pt κ, ({a} : Set (Pt κ)) ∉ U) ∧
    ∀ (ι : Type (u + 1)) (H : ι → Set (Pt κ)), #ι < Cardinal.lift.{u + 1} κ →
      (∀ i, H i ∈ U) → (⋂ i, H i) ∈ U

theorem mk_Iic_lt {κ : Cardinal.{u}} (unc : ℵ₀ < κ) (a : Pt κ) :
    #(Set.Iic a) < Cardinal.lift.{u + 1} κ := by
  have lim : Order.succ a.val < κ.ord :=
    (Cardinal.isSuccLimit_ord unc.le).succ_lt a.prop
  have inj : #(Set.Iic a) ≤ #(Set.Iio (Order.succ a.val)) := by
    refine Cardinal.mk_le_of_injective (f := fun x => ⟨x.val.val, ?_⟩) ?_
    · exact Order.lt_succ_iff.mpr (show x.val.val ≤ a.val from x.prop)
    · intro x y h
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext h)
  rw [Cardinal.mk_Iio_ordinal] at inj
  exact inj.trans_lt (Cardinal.lift_lt.mpr (Cardinal.lt_ord.mp lim))

/-- A measurable cardinal gives a complete measure on its ordinals. -/
noncomputable def completeOfMeasurable {κ : Cardinal.{u}} (h : IsMeasurableCard κ) :
    CompleteMeasure (Pt κ) := by
  choose unc U single comp using h
  exact
    { U := U
      single := single
      segment := fun a H hH => by
        have := comp (Set.Iic a) (fun b => H b.val) (mk_Iic_lt unc a) (fun b => hH b.val b.prop)
        apply Filter.mem_of_superset this
        intro x hx b hb
        exact Set.mem_iInter.mp hx ⟨b, hb⟩
      countable := fun H hH => by
        have := comp (ULift.{u + 1} ℕ) (fun i => H i.down) (by simpa using unc) (fun i => hH i.down)
        apply Filter.mem_of_superset this
        intro x hx
        exact Set.mem_iInter.mpr fun n => Set.mem_iInter.mp hx ⟨n⟩ }

open LogicUnity.TrackA LogicUnity.TrackA.Raw in
open RawBLPWellFormed RawMacroLeaves in
/-- **If a measurable cardinal exists, every valid pattern has a rank, and Qi's evaluator is
total.** -/
theorem ranked_of_measurable {κ : Cardinal.{u}} (h : IsMeasurableCard κ) :
    (∀ P : Pat, Valid P → Ranked P) ∧
      (∀ (P : Pat), Valid P → ∀ m : ℕ, 0 < m →
        ∃ v b, QiEvaluator.Computes P m v ∧ ∀ fuel ≥ b, QiEvaluator.eval fuel P m = some v) :=
  ranks_and_Qi_total_of_homogOmega (homogOmega_of_normal (completeOfMeasurable h).normal)

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.CompleteMeasure.normal
#print axioms LogicUnity.CrossRepo.SubtleOmega.ranked_of_measurable
