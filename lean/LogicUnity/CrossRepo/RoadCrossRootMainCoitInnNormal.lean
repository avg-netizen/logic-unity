import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnShort

/-!
# Completeness of the measure, and the example from normal measures

`IsMeasure.complete`: U is κ-complete for sequences with a number below δ; this is not assumed, it follows from the clause on
regressive functions. `normal_initial`: for normal measures on all subsets of κ and κ' and any two closed limits of closed
ordinals above them, the iterates of the two structures are initial parts of each other, without a hypothesis on well-order.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage)
open SubtleOmega (NormalMeasure)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}

/-- **Completeness.** R is a sequence of subsets of Ω with a number below δ, a < κ, and the sets with indices below a are large.
Then their intersection is large. -/
theorem IsMeasure.complete (hδ : LimC (typeLT A)) (m : IsMeasure c U) {R : Set (Fin 2 → Iio c)} (hR : NumR c U R)
    (a : Iio c) (all : ∀ i < a, {x | ![i, x] ∈ R} ∈ m.D hδ) : {x | ∀ i < a, ![i, x] ∈ R} ∈ m.D hδ := by
  obtain ⟨b, hb, e⟩ := hR
  obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b] (Fin.forall_fin_one.mpr hb)
  have hbd : b < d := hbd 0
  have ha : place a.1 < d := (place_lt.mpr a.2).trans h
  have h0 := hd.zero
  have key (i x : Iio c) : ![i, x] ∈ R ↔ pr (pr 0 (place i.1)) (place x.1) ∈ T (lift c U) b :=
    (rel_def hd hbd e).2 _
  have nY : Numb c U {x | ∀ i < a, ![i, x] ∈ R} := by
    obtain ⟨b', h1, h2⟩ := set_num (U := U) (X := {x | ∀ i < a, ![i, x] ∈ R}) hd h hd' hdd
      (Q := fun o => ∀ i, i < place a.1 → pr (pr 0 i) o ∈ T (lift c U) b) (by dfn hd) fun x => by
        constructor
        · intro k i hi
          obtain ⟨i, rfl⟩ := below (hi.trans (place_lt.mpr a.2))
          have hi' : i.1 < a.1 := place_lt.mp hi
          exact (key i x).mp (k i hi')
        · intro k i hi
          exact (key i x).mpr (k _ (place_lt.mpr hi))
    exact ⟨b', h1.trans l, h2⟩
  by_contra no
  have co : {x | ∀ i < a, ![i, x] ∈ R}ᶜ ∈ m.D hδ :=
    (m.mem_D hδ (numb_compl hδ nY)).mpr ((m.ultra _ nY).resolve_left fun k => no ((m.mem_D hδ nY).mpr k))
  obtain ⟨F, hF, eF⟩ := exists_least (N := lift c U) (n := 1) hd
    (G := fun v y => y < place a.1 ∧ ¬ pr (pr 0 y) (v 0).1 ∈ T (lift c U) b) (by dfn hd)
  have pos : 0 < place c := lt_of_le_of_lt zero_le (place_lt.mpr a.2)
  have lt (v) : F v < place c := by
    by_cases ex : ∃ y < d, y < place a.1 ∧ ¬ pr (pr 0 y) (v 0).1 ∈ T (lift c U) b
    · exact ((eF v).1 ex).1.1.trans (place_lt.mpr a.2)
    · rw [(eF v).2 ex]; exact pos
  choose f hf using fun s : Fin 1 → Iio c => below (lt (em h s))
  have fs : NumF c U fun t => (f t).1 := by
    obtain ⟨b', h1, h2⟩ := fn_num (U := U) (f := fun s => (f s).1) hd h hd' hdd hF fun s => (hf s).symm
    exact ⟨b', h1.trans l, h2⟩
  -- a missing index below a
  have miss (x : Iio c) (hx : x ∈ {x | ∀ i < a, ![i, x] ∈ R}ᶜ) :
      f (fun _ => x) < a ∧ ![f fun _ => x, x] ∉ R := by
    have : ∃ i < a, ![i, x] ∉ R := by
      by_contra k; push Not at k; exact hx k
    obtain ⟨i, hi, k⟩ := this
    have ex : ∃ y < d, y < place a.1 ∧ ¬ pr (pr 0 y) (em h (fun _ : Fin 1 => x) 0).1 ∈ T (lift c U) b :=
      ⟨place i.1, (place_lt.mpr i.2).trans h, place_lt.mpr hi, fun q => k ((key i x).mpr q)⟩
    obtain ⟨q1, q2⟩ := ((eF _).1 ex).1
    rw [← hf] at q1 q2
    have q3 : (f fun _ => x).1 < a.1 := place_lt.mp q1
    exact ⟨q3, fun q => q2 ((key _ x).mp q)⟩
  have reg : {x | f (fun _ => x) < x} ∈ m.D hδ := by
    filter_upwards [co, (m.mem_D hδ (numb_ioi hδ a)).mpr (m.tail a)] with x h1 h2
    exact (miss x h1).1.trans h2
  obtain ⟨z, hz⟩ := m.normal f fs ((m.mem_D hδ (numb_reg hδ fs)).mp reg)
  have hz := (m.mem_D hδ (numb_fiber hδ fs z)).mpr hz
  have nb : (m.D hδ).NeBot := (inner hδ m).neBot
  obtain ⟨x, h1, h2⟩ := nb.nonempty_of_mem (Filter.inter_mem co hz)
  have h2 : f (fun _ => x) = z := h2
  have za : z < a := h2 ▸ (miss x h1).1
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := nb.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem co hz) (all z za))
  have h2 : f (fun _ => x) = z := h2
  exact (miss x h1).2 (h2 ▸ h3)

/-- **The case of two normal measures on all subsets.** There is no hypothesis on the iterates. -/
theorem normal_initial {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} (W : NormalMeasure (Iio c))
    (W' : NormalMeasure (Iio c')) (hδ : LimC (typeLT A)) (hδ' : LimC (typeLT B))
    {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ) :
    (∃ e : InitialSeg
        ((· < ·) : (innerShort hδ (ofNormal W)).Iter (Stage θ) → (innerShort hδ (ofNormal W)).Iter (Stage θ) → Prop)
        ((· < ·) : (innerShort hδ' (ofNormal W')).Iter (Stage θ) → (innerShort hδ' (ofNormal W')).Iter (Stage θ) → Prop),
      (∀ p q, (innerShort hδ (ofNormal W)).C' p q ↔ (innerShort hδ' (ofNormal W')).C' (e p) (e q)) ∧
        ∀ q, (innerShort hδ (ofNormal W)).P' q ↔ (innerShort hδ' (ofNormal W')).P' (e q)) ∨
    ∃ e : InitialSeg
        ((· < ·) : (innerShort hδ' (ofNormal W')).Iter (Stage θ) → (innerShort hδ' (ofNormal W')).Iter (Stage θ) → Prop)
        ((· < ·) : (innerShort hδ (ofNormal W)).Iter (Stage θ) → (innerShort hδ (ofNormal W)).Iter (Stage θ) → Prop),
      (∀ p q, (innerShort hδ' (ofNormal W')).C' p q ↔ (innerShort hδ (ofNormal W)).C' (e p) (e q)) ∧
        ∀ q, (innerShort hδ' (ofNormal W')).P' q ↔ (innerShort hδ (ofNormal W)).P' (e q) :=
  inner_initial hδ _ hδ' _ r h hA hB

end LogicUnity.CrossRepo.MainCoitPart
