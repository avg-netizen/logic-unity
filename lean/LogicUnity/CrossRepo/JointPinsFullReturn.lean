import LogicUnity.CrossRepo.JointPinsFullAction

/-!
A returned point is forced by the returned coordinates, even for a nonextendible partial shift.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s₀" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)

open RealizeRestriction (TotalMap peel eventual_id skip Record rename)
variable {B : EmbeddingAlgebra.{u,w} A} {C : ComposeLaws B} {z : B.A}
variable {x y : A} {b c : B.A} {F : Finset ℕ} {σ : ℕ → ℕ}
variable (v : Pattern H A B z)
local notation "orb" => kappa B z
namespace Pattern
include v
omit v in
theorem order_on (e : ∀ i ∈ F, B.act b (orb i) = orb (σ i)) :
    StrictMonoOn σ (F : Set ℕ) := by
  intro i u j w h
  apply (kappa_strictMono B z).lt_iff_lt.mp
  rw [←e i u,←e j w]
  exact B.act_strictMono _ (kappa_strictMono _ _ h)

theorem forced (C : ComposeLaws B) (hx : x.val ∈ H)
    (e : ∀ i ∈ slots x.val, B.act b (orb i) = orb (σ i)) :
    (B.act b x).val = rename σ x.val := by
  have hb : (B.act b x).val ∈ H := (v.test b x hx).mpr fun i m => ⟨_,(e i m).symm⟩
  obtain ⟨p,q,hp,hq,t⟩ := merge _ (order_on e)
  obtain ⟨a,u⟩ := v.total C hp
  obtain ⟨d,w⟩ := v.total C hq
  have l : B.act (C.comp a b) x = B.act d x := by
    apply (v.compare _ _ x hx).mpr
    intro i m
    rw [C.act_comp,e i m,u.1,w.1,t i m]
  apply (shift_strictMono M _ hp.1).injective
  rw [RealizeRestriction.shift_rename _ hq.1 _ t,←u.2 _ hb,←C.act_comp,l,w.2 x hx]

theorem graph (C : ComposeLaws B) (hx : x.val ∈ H) (hy : y.val ∈ H) :
    B.act b x = y ↔ ∃ σ : ℕ → ℕ,
      (∀ i ∈ slots x.val, B.act b (orb i) = orb (σ i)) ∧ rename σ x.val = y.val := by
  constructor
  · rintro rfl
    have u := (v.test b x hx).mp hy
    unfold Set.range at u
    simp only [Set.mem_setOf_eq] at u
    choose! σ h using u
    exact ⟨σ,fun i m => (h i m).symm,(v.forced C hx (fun i m => (h i m).symm)).symm⟩
  rintro ⟨σ,h,t⟩
  exact Subtype.ext ((v.forced C hx h).trans t)

theorem image_support (C : ComposeLaws B) (hx : x.val ∈ H)
    (e : ∀ i ∈ slots x.val, B.act b (orb i) = orb (σ i)) :
    slots (B.act b x).val = (slots x.val).image σ := by
  obtain ⟨p,q,hp,hq,t⟩ := merge _ (order_on e)
  apply Finset.image_injective hp.1.injective
  rw [←slots_shift hp.1,v.forced C hx e,RealizeRestriction.shift_rename _ hq.1 _ t,
    slots_shift,Finset.image_image]
  exact Finset.image_congr fun i m => (t i m).symm

end Pattern

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.order_on
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.forced
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.graph
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.image_support
