import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldMain
/-! audit-movers, part B: the theorems named in ROADMAP.md with all hypotheses written out. Scratch, not a library module. -/
namespace AuditMovers
open Set Ordinal Cardinal
open LogicUnity.CrossRepo LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainCoitPart.Dir LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open LogicUnity.CrossRepo.MainCoit (Stage)
open Rel Str Cert
set_option autoImplicit false
universe u
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {B : Type u} [LinearOrder B] [WellFoundedLT B] {d : B} {V' : Set ZFSet.{u}}

/-- `ultrapower_level`: only 0 < δ, ω·δ = δ, V normal, W a well-order, N well-founded. -/
example (h0 : 0 < typeLT A) (h : ω * typeLT A = typeLT A) (H : NormalAt V (place c) (typeLT A)) (W : Type u) [LinearOrder W] [WellFoundedLT W] {N : Str.{u+1}}
    (hN : IterOf (S₀ := levS A V) (Cld.kp V c) W N) (wf : WellFounded N.E) :
    ∃ (δ' κ' : Ordinal.{u}) (V' : Set ZFSet.{u}), (0 < δ' ∧ ω * δ' = δ') ∧ typeLT A ≤ δ' ∧ κ' < δ' ∧ NormalAt V' κ' δ' ∧ Nonempty (Iso N (levZ V' δ')) :=
  ultrapower_level (c := c) ⟨h0, h⟩ H W hN wf

/-- `compare_theta`: two different κ, two different lengths, one θ. -/
example (h1 : 0 < typeLT A ∧ ω * typeLT A = typeLT A) (H : NormalAt V (place c) (typeLT A)) (h2 : 0 < typeLT B ∧ ω * typeLT B = typeLT B) (H' : NormalAt V' (place d) (typeLT B))
    {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ) {N N' : Str.{u+1}} (hN : IterOf (S₀ := levS A V) (Cld.kp V c) (Stage θ) N)
    (hN' : IterOf (S₀ := levS B V') (Cld.kp V' d) (Stage θ) N') (wf : WellFounded N.E) (wf' : WellFounded N'.E) :
    (∃ j : N.M → N'.M, Str.Init j) ∨ ∃ j : N'.M → N.M, Str.Init j := compare_theta h1 H r h h2 H' hA hB hN hN' wf wf'

/-- Closed means ω^(ω^a), a > 0; the property is weaker. -/
example (a : Ordinal.{u}) (h : 0 < a) : Closed (ω ^ (ω ^ a)) := closed_opow.mpr ⟨a, h, rfl⟩

/-- κ + ω^ω has the property and is not closed for κ ≥ ω^ω. -/
example (κ : Ordinal.{u}) (h : ω ^ (ω : Ordinal.{u}) ≤ κ) : Omc (κ + ω ^ (ω : Ordinal.{u})) ∧ ¬ Closed (κ + ω ^ (ω : Ordinal.{u})) := by
  refine ⟨omc_near κ, fun c => ?_⟩
  have p : (0 : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := opow_pos _ omega0_pos
  have := c.add (a := κ) (b := κ) (lt_add_of_pos_right _ p) (lt_add_of_pos_right _ p)
  exact absurd ((add_le_add_right h κ).trans_lt this) (lt_irrefl _)

/-- The property says that ω^ω divides δ, for δ > 0. -/
example (δ : Ordinal.{u}) (h : 0 < δ) : Omc δ ↔ ω ^ (ω : Ordinal.{u}) ∣ δ := by
  have w : (ω : Ordinal.{u}) * ω ^ (ω : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) := by
    have : ω ^ (1 : Ordinal.{u}) * ω ^ (ω : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) := by rw [← opow_add, one_add_omega0]
    rwa [opow_one] at this
  constructor
  · intro H
    refine Ordinal.dvd_of_mod_eq_zero ?_
    by_contra c
    have l := Ordinal.mod_lt δ (opow_pos (ω : Ordinal.{u}) omega0_pos).ne'
    obtain ⟨o, ho, l⟩ := (Ordinal.lt_opow_of_isSuccLimit omega0_pos.ne' isSuccLimit_omega0).mp l
    obtain ⟨n, rfl⟩ := lt_omega0.mp ho
    rw [opow_natCast] at l
    have e := Ordinal.div_add_mod δ (ω ^ (ω : Ordinal.{u}))
    have l1 : ω ^ (ω : Ordinal.{u}) * (δ / ω ^ (ω : Ordinal.{u})) < δ := (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr c)).trans_eq e
    have l2 := (H.add l1 n).trans_eq e.symm
    exact lt_asymm l ((add_lt_add_iff_left _).mp l2)
  · rintro ⟨r, rfl⟩
    exact ⟨h, by rw [← mul_assoc, w]⟩

#print axioms Cld.level_closed
#print axioms Cld.theta_closed
#print axioms Cld.ultrapower_level
#print axioms Cld.ultrapower_theta
#print axioms Cld.compare_theta
#print axioms Cld.stage_add
#print axioms Cld.iterOf_add
#print axioms Cld.stage_compare
#print axioms Cld.stage_closed
#print axioms Cld.agree
#print axioms Cld.same_of_maps
#print axioms Cld.Stages.agree_club
#print axioms Cld.Stages.pred_notin
#print axioms Cld.exists_closed
#print axioms Cld.exists_near
#print axioms Cld.od_all
#print axioms Cld.choice_ae
end AuditMovers
