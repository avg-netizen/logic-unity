import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageComp
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeak

/-! Audit 32, A: the theorems on the stages do not hold emptily, and in which sense V' is the image of V. -/
namespace LogicUnity.CrossRepo.MainCoitPart.Audit32
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str Stg
set_option autoImplicit false
universe u

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {W : Type u} [LinearOrder W] [WellFoundedLT W]
variable [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))]

/-- **V_b is not the set of the images of the elements of V_a**: the final segment {x < κ_b : κ_a < x} is in V_b and is no image. -/
theorem not_pointwise {a b : W} (h : a < b) : ∃ y : Lev (vv hE H b) (dl hE H b), y.1 ∈ vv hE H b ∧ ∀ x, pi hE H h.le x ≠ y := by
  have t := (norI hE H (Iio b)).tail (kp hE H a) (kap_lt hE H h)
  refine ⟨⟨_, stV_lev hE H (Iio b) t⟩, t, fun x e => ?_⟩
  have hx : x.1 ∈ vv hE H a := (pi_big hE H h.le x).mp (by rw [e]; exact t)
  have k := ((pred_iff hE H h x).mp hx).2
  rw [e] at k
  have k' : (kp hE H a).toZFSet ∈ ZFSet.sep (fun x => (kp hE H a).toZFSet ∈ x) (kp hE H b).toZFSet := k
  exact ZFSet.mem_irrefl _ (ZFSet.mem_sep.mp k').2
end

/-- **The hypotheses are met together** by the structures of `exists_level_card`: all stages are well-founded, along every well-order W, and for I with
fewer than θ elements the iterated ultrapower of length θ of the stage at I exists and is well-founded. -/
theorem met {κ : Cardinal.{u}} (h : ℵ₀ < κ) (hyp : ∀ δ < (Order.succ κ).ord, Answers κ.ord.ToType δ) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (hE : Ample (typeLT A)) (V : Set ZFSet.{u}) (H : NormalAt V (place c) (typeLT A)),
      place c = κ.ord ∧ (∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (a : W), WellFoundedLT (OI hE H (Iio a))) ∧
      ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], ∃ _ : WellFoundedLT (OI hE H I), ∀ θ : Cardinal.{u}, ℵ₀ < θ → #I < θ →
        ∃ N : Str.{u+1}, IterOf (kapL (cI hE H I) (VI hE H I) (ampI hE H I)) (Stage θ) N ∧ WellFounded N.E := by
  obtain ⟨A, i1, i2, c, hE, V, H, e, -, wf, -⟩ := exists_level_card h hyp
  refine ⟨A, i1, i2, c, hE, V, H, e, fun W _ _ a => wf_ord hE H _ (wf (Iio a)), fun I _ _ => ⟨wf_ord hE H _ (wf I), fun θ h0 hI => ?_⟩⟩
  have := wf_ord hE H _ (wf I)
  exact ⟨siterS hE H (Stage θ), (stage_theta hE H I h0 hI _).mpr (siter_iterOf hE H (Stage θ)), wf (Stage θ)⟩

end LogicUnity.CrossRepo.MainCoitPart.Audit32
#print axioms LogicUnity.CrossRepo.MainCoitPart.Audit32.not_pointwise
#print axioms LogicUnity.CrossRepo.MainCoitPart.Audit32.met
