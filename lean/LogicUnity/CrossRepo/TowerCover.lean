import LogicUnity.CrossRepo.TowerBase

/-! Recovering ordinals from preimages of the atoms in their hereditary support. -/
namespace LogicUnity.CrossRepo
open Ordinal Order Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

theorem liftEps_one (H : EpsilonAtom → O) : liftEps H 1 = 1 := by
  refine (EpsTerm.val_congr_support _ ?_).trans (EpsTerm.val_code 1)
  intro i hi
  have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hi
  rw [EpsTerm.val_code] at le
  exact ((one_lt_omega0.trans (omega_lt_of_epsilon i.property)).not_ge le).elim

/-- To invert the lifted assignment at an ordinal, it suffices to invert
the atom assignment on its finite hereditary support. -/
theorem liftEps_cover {H : EpsilonAtom → O} (hm : StrictMono H)
    (he : ∀ i, (ω:O)^H i=H i) {u : O}
    (cover : ∀ i ∈ (EpsTerm.code u).support, ∃ j : EpsilonAtom, H j=i.val) :
    ∃ v, liftEps H v=u := by
  let B := (EpsTerm.code u).support
  let f : EpsilonAtom → EpsilonAtom := fun i =>
    if hi : i ∈ B then (cover i hi).choose else i
  have inv (i : EpsilonAtom) (hi : i ∈ B) : H (f i) = i.val := by
    rw [show f i = (cover i hi).choose from dif_pos hi]
    exact (cover i hi).choose_spec
  have fm : StrictMonoOn f ↑B := by
    intro i hi j hj ij
    apply hm.lt_iff_lt.mp
    rw [inv i hi,inv j hj]
    exact ij
  have mono : StrictMono (fun i => (⟨H i,he i⟩ : EpsilonAtom)) := fun _ _ h => hm h
  have fq (i : EpsilonAtom) (hi : i ∈ B) : (f i).val < ε_ (u+1) := by
    have le : (f i).val ≤ H (f i) := mono.le_apply
    rw [inv i hi] at le
    have iu := EpsTerm.atom_le_val _ (EpsTerm.code_valid u) hi
    rw [EpsTerm.val_code] at iu
    exact (le.trans iu).trans_lt (epsStage_lt u 0)
  obtain ⟨v,_,recover⟩ := finite_substitution (x:=u) (omega0_opow_epsilon (u+1)) f fm fq
  have eq := recover (EpsTerm.code v).support (fun i => H i.val)
    (fun i hi _ => inv i hi) (Finset.Subset.refl _)
  rw [moveByEpsilon_apply (Finset.Subset.refl _),EpsTerm.val_restrict] at eq
  exact ⟨v,eq⟩

end LogicUnity.CrossRepo
