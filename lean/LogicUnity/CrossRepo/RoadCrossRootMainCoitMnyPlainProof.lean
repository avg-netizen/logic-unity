import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyPlain
import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyExact
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMixProof

/-!
# The statements of `RoadCrossRootMainCoitMnyPlain` are theorems

`plus_exists`, `disagree_plus_l`, `disagree_kappa`, `disagree_full`, `relations_enough`, `family_bound`, `family_card`.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place)
open MainCoitPart.Sam (fam)
open MainCoitPart.Mny (OntoL plusL)

set_option autoImplicit false

universe u

theorem onto_iff {V : Set ZFSet.{u}} {κ i : Ordinal.{u}} : OntoIn V κ i ↔ OntoL V κ i := by
  simp only [OntoIn, OntoL, L_eq]

theorem isPlus_iff {V : Set ZFSet.{u}} {κ ν : Ordinal.{u}} : IsPlus V κ ν ↔ ν = plusL V κ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine le_antisymm (not_lt.mp fun l => ?_) (csInf_le' (s := {ν | κ < ν ∧ ¬ OntoL V κ ν}) ⟨h1, fun h => h2 (onto_iff.mpr h)⟩)
    exact MainCoitPart.Mny.not_onto_plus (onto_iff.mp (h3 _ MainCoitPart.Mny.kap_lt_plus l))
  · rintro rfl
    refine ⟨MainCoitPart.Mny.kap_lt_plus, fun h => MainCoitPart.Mny.not_onto_plus (onto_iff.mp h), fun i h1 h2 => ?_⟩
    by_contra no
    exact not_lt.mpr (csInf_le' (s := {ν | κ < ν ∧ ¬ OntoL V κ ν}) ⟨h1, fun h => no (onto_iff.mpr h)⟩) h2

theorem plus_exists : PlusExists.{u} := fun κ V =>
  ⟨⟨plusL V κ, isPlus_iff.mpr rfl, fun _ h => isPlus_iff.mp h⟩, fun _ h => isPlus_iff.mp h ▸ MainCoitPart.Mny.plus_le⟩

theorem disagree_plus_l : DisagreePlusL.{u} := by
  intro κ V h ν hν
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  obtain ⟨W, d, y, h1, h2⟩ := MainCoitPart.Mny.disagree_plus h.measure
  have e : ν = plusL (fam h.measure) (typeLT (Iio c)) := by rw [fam_measure h, type_below]; exact isPlus_iff.mp hν
  rw [← e] at h1 h2
  exact ⟨W, d, y, fun i hi => differ_of h (h1 i hi), fun i j l hj => ⟨by rw [L_eq]; exact (h2 i j l hj).2.1, (h2 i j l hj).2.2.2⟩⟩

theorem disagree_kappa : DisagreeKappa.{u} := by
  intro κ V h
  constructor
  · obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
    obtain ⟨θ, -, hθ, eθ⟩ := MainCoitPart.Dis.fam_card h.measure
    rw [type_below] at eθ
    rw [← eθ, Cardinal.card_ord]; exact hθ
  · obtain ⟨W, d, y, h1, h2⟩ := disagree_plus_l κ V h _ (isPlus_iff.mpr rfl)
    exact ⟨W, d, y, fun i hi => h1 i (hi.trans MainCoitPart.Mny.kap_lt_plus), fun i j l hj => h2 i j l (hj.trans MainCoitPart.Mny.kap_lt_plus)⟩

theorem disagree_full : DisagreeFull.{u} := fun κ V h p => disagree_plus_l κ V h _ p

theorem relations_enough : RelationsEnough.{u} := by
  intro κ V h H
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  have := MainCoitPart.Mny.plus_full h.measure fun S hS => by
    obtain ⟨e, he⟩ := H S hS
    exact ⟨e, by rw [fam_measure h, ← L_eq]; exact he⟩
  rw [fam_measure h, type_below, MainCoitPart.Stg.card_place] at this
  exact isPlus_iff.mpr this.symm

theorem family_bound : FamilyBound.{u} := fun _ _ _ _ _ _ h =>
  ⟨fun i hi => ⟨(h.1 i hi).small.normal.sub _ (h.1 i hi).large, _, (h.1 i hi).mem'⟩, fun i j l hj e => (h.2 i j l hj).2 (e ▸ (h.1 j hj).large)⟩

theorem family_card : FamilyCard.{u} := by
  intro κ ν μ V V' d y h hμ F
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  obtain ⟨b1, b2⟩ := family_bound _ _ _ _ _ _ F
  have s := MainCoitPart.Mny.subsets_card h.measure
  rw [fam_measure h, type_below, ← isPlus_iff.mp hμ] at s
  have := Cardinal.mk_le_of_injective (f := fun i : Iio ν => (⟨y i.1, (b1 i.1 i.2).1, by obtain ⟨e, he⟩ := (b1 i.1 i.2).2; exact ⟨e, by rwa [L_eq] at he⟩⟩ : {y : ZFSet.{u} | y ⊆ (place c).toZFSet ∧ ∃ E, y ∈ MainCoitPart.Rel.Lev V E})) fun i j e => by
    have e := congrArg Subtype.val e
    rcases lt_trichotomy i.1 j.1 with l | l | l
    · exact absurd e (b2 _ _ l j.2)
    · exact Subtype.ext l
    · exact absurd e.symm (b2 _ _ l i.2)
  have := this.trans s
  rw [Cardinal.mk_Iio_ordinal] at this
  exact Cardinal.lift_le.mp this

end LogicUnity.CrossRepo.PlainMeas
