import LogicUnity.CrossRepo.ImageCoreCrossingRoomMotion
import LogicUnity.CrossRepo.ImageCoreOrdinalStages
import LogicUnity.CrossRepo.ImageCoreCofinalLiftChainWitness

/-!
# Transferring finite depth witnesses to every possible signed start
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
open ImageCoreOrdinal
open Ordinal
open scoped Ordinal
variable {α β γ : Ordinal.{u}}

/-- Positive forcing on one finite support arbitrarily high in the
part of Ω with countable initial segments. -/
def HighForce (α : Ordinal.{u}) : Prop :=
  ∀ a : Ω, (Set.Iio a).Countable →
    ∃ x H, (∀ z ∈ H, a < z) ∧ ImageCoreOrdinal.Forces reg α x H

theorem active_forces_zetaZero (v : ActiveEdge a b) :
    ∃ H, b ∈ H ∧ (∀ z ∈ H, a ≤ z) ∧ ImageCoreOrdinal.Forces reg zetaZero a H := by
  obtain ⟨H,i,j,l,u⟩ := v.test reg (d:=O)
  exact ⟨H,j,l,i,fun _ m => ImageCoreOrdinal.Wide.depth_zetaZero reg (u _ m)⟩

theorem highForce_zetaZero : HighForce reg zetaZero := by
  intro x c
  obtain ⟨a,b,t,w⟩ := active_chain reg c 0
  obtain ⟨G,_,i,j⟩ := active_forces_zetaZero reg w
  exact ⟨a,G,fun _ l => t.trans_le (i _ l),j⟩

/-- One additional earlier point inside the diagram ensures a strict
height estimate even if its copy begins exactly at a. -/
theorem HighForce.gap (v : HighForce reg α) (c : (Set.Iio a).Countable) :
    ∃ G : Finset Ω, (∀ x ∈ G, a ≤ x) ∧
      ∀ b, Fits G a b → ∃ r H, a < r ∧ r < b ∧ (∀ x ∈ H, a < x ∧ x < b) ∧
        ImageCoreOrdinal.Forces reg α r H ∧ position a + ω ^ α < position b := by
  obtain ⟨x,H,i,j⟩ := v _ c
  have u := Finset.subset_insert a H
  have w := Finset.mem_insert_self a H
  refine ⟨insert a H,fun _ k => (Finset.mem_insert.mp k).elim Eq.ge
    (fun h => (i _ h).le),?_⟩
  rintro b ⟨f,t,m,k⟩
  have q : PosCopy O H f := ⟨fun _ h _ l => m _ (u h) _ (u l),
    fun y _ l => (l.not_ge (botI_le reg y)).elim,
    fun _ _ g => k _ _ (fun _ l => u (g _ l))⟩
  have step (y) (l : y ∈ H) : a < f y ∧ f y < b :=
    ⟨(t _ w).1.trans_lt (m _ w _ (u l) (i _ l)),(t _ (u l)).2⟩
  obtain ⟨l,r⟩ := step _ j.1
  have h := j.image reg q
  refine ⟨f x,_,l,r,?_,h,((h.here reg).height reg l).trans_lt (position_strict r)⟩
  intro z e
  obtain ⟨z,n,rfl⟩ := Finset.mem_image.mp e
  exact step _ n

theorem UpperAge.depth_bound (v : UpperAge a b) (c : (Set.Iio a).Countable)
    (k : HighForce reg α) : position a + ω ^ α < position b := by
  obtain ⟨G,i,t⟩ := k.gap reg c
  obtain ⟨_,_,_,_,_,_,h⟩ := t _ (v G i)
  exact h

include reg in
theorem UpperAge.above_zetaZero (v : UpperAge a b) (c : (Set.Iio a).Countable) :
    position a + zetaZero < position b := by
  simpa only [opow_zetaZero] using v.depth_bound reg c (highForce_zetaZero reg)

#print axioms active_forces_zetaZero
#print axioms highForce_zetaZero
#print axioms HighForce.gap
#print axioms UpperAge.depth_bound
#print axioms UpperAge.above_zetaZero

end LogicUnity.CrossRepo.ImageCoreCofinalLift
