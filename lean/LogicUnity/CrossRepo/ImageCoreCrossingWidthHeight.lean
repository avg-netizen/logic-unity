import LogicUnity.CrossRepo.ImageCoreCrossingHeight
import LogicUnity.CrossRepo.ImageCoreCrossingRestoreFailure
import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPastePin

/-!
# Ordinal height of a moving pivot with finite or infinite room
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

open Ordinal
open scoped Ordinal

omit [WellFoundedLT Ω] in
theorem not_preceded_iff (x : Ω) :
    (∀ y, ¬ y ⋖ x) ↔ ∀ y < x, ∃ z, y < z ∧ z < x := by
  constructor
  · intro h y v
    by_contra! w
    exact h y ⟨v,fun {_} j k => k.not_ge (w _ j)⟩
  intro h y v
  obtain ⟨z,k,j⟩ := h y v.1
  exact v.2 k j

theorem limit_height (k : ∀ y, ¬y ⋖ a) (pa : p < a) :
    position p + ω ≤ position a := by
  rw [← Ordinal.opow_one ω, ← zero_add (1 : Ordinal.{u})]
  apply accumulate_opow pa
  intro x xa
  obtain ⟨y,i,j⟩ := (not_preceded_iff a).mp k x xa
  exact ⟨_,j,by rw [Ordinal.opow_zero];exact Order.succ_le_iff.mpr (position_strict i)⟩

theorem Width.height (v : Width reg n a b) (pa : p < a) :
    position p + ω ^ ((n : Ordinal.{u}) + 1) ≤ position a := by
  induction n generalizing a b p with
  | zero =>
    rw [Nat.cast_zero,zero_add,Ordinal.opow_one]
    exact limit_height v.pin.no_prev pa
  | succ n ih =>
    rw [Nat.cast_succ]
    apply accumulate_opow pa
    intro x k
    obtain ⟨r,i,j,w⟩ := v.incoming {x} (by simpa)
    exact ⟨r,i,ih w (j _ (Finset.mem_singleton_self _))⟩

theorem Wide.height (v : Wide reg a b) (pa : p < a) :
    position p + ω ^ (ω : Ordinal.{u}) ≤ position a := by
  have W := (Ordinal.isNormal_add_right (position p)).comp
    (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω))
  apply (W.le_iff_forall_le Ordinal.isSuccLimit_omega0).mpr
  intro β k
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp k
  exact (W.monotone (Order.le_succ _)).trans ((v n).height reg pa)

include reg in
theorem limit_roof_height (h : Fact [a,b,z] 1) (k : ∀ y, ¬y ⋖ z) (pa : p < a) :
    position p + ω ^ (ω : Ordinal.{u}) ≤ position a :=
  (Wide.some reg h (crest_le (run_below reg (triple_shape h).2 k))).height reg pa

include reg in
theorem Cut.late_missing (c : Cut a) (r : Reach a z) (az : a < z)
    (k : ∀ y, ¬y ⋖ z) (u : ¬Pin a z) :
    ∃ b t, a < b ∧ Fact [b,t,z] 1 ∧
      position a + ω ^ (ω : Ordinal.{u}) ≤ position b := by
  have h : ∃ b t, a ≤ b ∧ Fact [b,t,z] 1 := by
    by_contra! s
    exact u (c.pin_of_empty_top reg az r s)
  obtain ⟨b,t,v,g⟩ := h
  have l := v.lt_of_ne fun e => k _ (c.first.sparse.triple_covBy (e.symm ▸ g))
  exact ⟨_,_,l,g,limit_roof_height reg g k l⟩

include reg in
theorem Cut.early_limit_pin (c : Cut a) (r : Reach a z) (az : a < z)
    (k : ∀ y, ¬y ⋖ z) (u : position z ≤ position a + ω ^ (ω : Ordinal.{u})) : Pin a z := by
  by_contra m
  obtain ⟨_,_,_,g,j⟩ := c.late_missing reg r az k m
  obtain ⟨t,y⟩ := triple_shape g
  exact (position_strict (t.trans y)).not_ge (u.trans j)

#print axioms limit_height
#print axioms Width.height
#print axioms Wide.height
#print axioms limit_roof_height
#print axioms Cut.late_missing
#print axioms Cut.early_limit_pin

end LogicUnity.CrossRepo.ImageCoreCofinalLift
