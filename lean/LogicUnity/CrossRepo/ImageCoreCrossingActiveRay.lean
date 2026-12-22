import LogicUnity.CrossRepo.ImageCoreCrossingInterpolation

/-!
# A common head for arbitrarily high active roofs on the countable part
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

/-- There are countable diagrams of two linked triples with first
point fixed and second point as high as desired. -/
def ActiveRay (a : Ω) : Prop :=
  ∀ t : Ω, (Set.Iio t).Countable →
    ∃ b x y z, t < b ∧ (Set.Iio z).Countable ∧ Fact [a,b,x] 1 ∧ Fact [x,y,z] 1

include reg in
theorem high_activeRay (ca : (Set.Iio a).Countable) :
    ∃ r, a < r ∧ (Set.Iio r).Countable ∧ ActiveRay r := by
  obtain ⟨p,k⟩ : ∃ p : Ordinal.{0}, UncountableCut p := ⟨_,uncountable_ordinal⟩
  obtain ⟨x,y,z,l,h⟩ := SetHull.above p
  have un := reg_nomax reg_ordinal
  obtain ⟨B,f,s,i,d,m,b⟩ := k.collapse (A:={x,y,z}) reg un (by simp) ca
  have ix : x ∈ B := s (by simp)
  have iy : y ∈ B := s (by simp)
  have iz : z ∈ B := s (by simp)
  have cr := m.small d i
  refine ⟨_,b,cr,?_⟩
  intro t u
  have cnt : (Set.Iio (max t (f p))).Countable := by
    rcases le_total t (f p) with v|v
    · rwa [max_eq_right v]
    · rwa [max_eq_left v]
  obtain ⟨C,g,bc,_,j,w,r⟩ := k.collapse reg un d.count cnt
  obtain ⟨tr,pr⟩ := max_lt_iff.mp r
  exact ⟨g p,g x,g y,g z,tr,w.small j (bc iz),m.long_row w d bc i k ix l pr,
    (w.facts [x,y,z] 1 (by simp [bc ix,bc iy,bc iz])).mp h⟩

theorem ActiveRay.pins (v : ActiveRay a) (k : (Set.Iio q).Countable) :
    ∃ b, q < b ∧ Pin a b := by
  obtain ⟨b,x,_,_,l,_,t,_⟩ := v _ k
  exact ⟨b,l,x,t⟩

theorem ActiveRay.cut_le (v : ActiveRay a) (k : (Set.Iio q).Countable)
    (s : Cut q) : q ≤ a := by
  obtain ⟨b,x,_,_,l,_,t,_⟩ := v _ k
  exact le_of_not_gt fun e =>
    l.not_ge (s t (by simp) ⟨a,by simp,e⟩ b (by simp)).le

theorem ActiveRay.pin_core (v : ActiveRay a) (k : (Set.Iio q).Countable)
    (s : PosCoreI q) (l : a < q) : Pin a q := by
  obtain ⟨b,t,h⟩ := v.pins k
  exact h.ancestor l ⟨t.le,Local.of_covers s⟩

#print axioms high_activeRay
#print axioms ActiveRay.pins
#print axioms ActiveRay.cut_le
#print axioms ActiveRay.pin_core

end LogicUnity.CrossRepo.ImageCoreCofinalLift
