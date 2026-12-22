import LogicUnity.CrossRepo.ImageCoreCrossingAmplify

/-!
# Signed reflection with a fixed head at unboundedly many countable points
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

/-- Images of the first uncountable ordinal under countable
diagram collapses with a distinguished triple further up. -/
def HullHead (a : Ω) : Prop :=
  ∃ (p x y z : Ordinal.{0}) (B : Set Ordinal.{0}) (f : Ordinal.{0} → Ω),
    UncountableCut p ∧ p < x ∧ Fact [x,y,z] 1 ∧ DiagramHull B ∧ Collapse B f ∧
    p ∈ B ∧ x ∈ B ∧ y ∈ B ∧ z ∈ B ∧ f p = a

def SignedPin (a b : Ω) :=
  a < b ∧ ∀ F : Finset Ω, (∀ x ∈ F, x ≤ b) →
    ∃ h, Copy a F h ∧ h b = a ∧ ∀ x ∈ F, x < b → h x < a

include reg in
theorem hullHead_above (k : (Set.Iio a).Countable) : ∃ r, a < r ∧ HullHead r := by
  obtain ⟨p,t⟩ : ∃ p : Ordinal.{0}, UncountableCut p := ⟨_,uncountable_ordinal⟩
  obtain ⟨x,y,z,l,h⟩ := SetHull.above p
  obtain ⟨B,f,s,i,d,m,b⟩ := t.collapse (A:={x,y,z}) reg (reg_nomax reg_ordinal) (by simp) k
  exact ⟨_,b,p,x,y,z,B,f,t,l,h,d,m,i,s (by simp),s (by simp),s (by simp),rfl⟩

theorem HullHead.small (v : HullHead a) : (Set.Iio a).Countable := by
  obtain ⟨_,_,_,_,_,_,_,_,_,d,m,i,_,_,_,rfl⟩ := v
  exact m.small d i

include reg in
theorem HullHead.later (v : HullHead a) (k : (Set.Iio t).Countable) :
    ∃ b x y z, t < b ∧ HullHead b ∧ SignedPin a b ∧
      Fact [a,b,x] 1 ∧ Fact [x,y,z] 1 ∧ (Set.Iio z).Countable := by
  have small := v.small
  obtain ⟨p,x,y,z,B,f,u,l,h,d,m,i,ix,iy,iz,rfl⟩ := v
  have cnt : (Set.Iio (max t (f p))).Countable := by
    rcases le_total t (f p) with w|w
    · rwa [max_eq_right w]
    · rwa [max_eq_left w]
  obtain ⟨C,g,bc,j,e,w,r⟩ := u.collapse reg (reg_nomax reg_ordinal) d.count cnt
  obtain ⟨tr,pr⟩ := max_lt_iff.mp r
  refine ⟨g p,g x,g y,g z,tr,⟨p,x,y,z,C,g,u,l,h,e,w,j,bc ix,bc iy,bc iz,rfl⟩,
    ⟨pr,?_⟩,m.long_row w d bc i u ix l pr,
    (w.facts [x,y,z] 1 (by simp [bc ix,bc iy,bc iz])).mp h,w.small e (bc iz)⟩
  intro F low
  have top : ∀ t ∈ insert (g p) F, t < g x := by
    intro t it
    have a := w.mono _ j _ (bc ix) l
    exact (Finset.mem_insert.mp it).elim (fun s => s.trans_lt a) (fun s => (low _ s).trans_lt a)
  obtain ⟨q,c,_,align⟩ := m.pull_below w d bc i u.2 ix top
  have im := Finset.mem_insert_self (g p) F
  have eq := align p i im
  exact ⟨q,copy_mono_subset c (Finset.subset_insert ..),eq,
    fun _ s z => (c.1 _ (Finset.mem_insert_of_mem s) _ im z).trans_eq eq⟩

include reg in
theorem HullHead.core (v : HullHead a) : CoreI a := by
  obtain ⟨_,cov,c,_⟩ := next_spec reg v.small
  obtain ⟨b,_,_,_,l,_,s,_⟩ := v.later reg c
  intro F
  obtain ⟨f,h,k⟩ := cov F
  have j (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have m : ∀ x ∈ F.image f, x ≤ b := by
    intro x i
    obtain ⟨z,r,rfl⟩ := Finset.mem_image.mp i
    exact ((k _ r).trans l).le
  obtain ⟨g,u,_,w⟩ := s.2 _ m
  exact ⟨_,h.comp j u,fun _ i => w _ (j _ i) ((k _ i).trans l)⟩

#print axioms hullHead_above
#print axioms HullHead.small
#print axioms HullHead.later
#print axioms HullHead.core

end LogicUnity.CrossRepo.ImageCoreCofinalLift
