import LogicUnity.CrossRepo.JointPinsClosureOverlapQuiet

/-!
# The overlapping pair is isolated on both sides of the lower input
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}

variable (D : Overlap hreg q d a p c t δ u w v l)
include D

theorem Overlap.clear (h : j < u) : ¬Age a j u := by
  classical
  intro E
  let F : Finset Ω := {a,j,u}
  have X : a ∈ F := by simp [F]
  have Y : j ∈ F := by simp [F]
  have Z : u ∈ F := by simp [F]
  obtain ⟨_,f,P,_,_,_,L,K,_,_,_,R,T,_⟩ :=
    D.reflect hreg D.stuck.limit.1 (F:=F) (by
      intro z m
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      exacts [(D.age.lo.trans D.lt).le,(h.trans D.lt).le,D.lt.le])
  have A := E.map P X Y Z
  have W := JointPinsCoreHardWalls.reach_trans R (D.stuck.limit.reach hreg D.stuck.lt.le).2
  exact (T.middle _ L K W).2.2 _ (P.mono _ Y _ Z h) A

theorem Overlap.empty (h : u < j) (k : j < v) : ¬AnyMotion (o) d j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro ⟨_,M⟩
  obtain ⟨p,H⟩ := exists_covBy_of_noMaxOrder j
  exact M.1.ne (D.quiet hreg (M.trim H).2
    ((le_of_not_gt ((D.step hreg).2 h)).trans_lt H.lt) (le_of_not_gt (H.2 k))
      (i := 1) (by decide) le_rfl (D.low.1.trans D.low.hi).le)

theorem Overlap.unique (g : a < j) (k : j < v) (R : Reach j v) : j = u := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,H⟩ := exists_covBy_of_noMaxOrder j
  rcases lt_trichotomy j u with s|s|s
  · exact (D.clear hreg s ((R.lower s.le D.lt.le).param g)).elim
  · exact s
  exact (D.empty hreg s k ⟨_,pull_reach hreg D.high R (D.first.1.trans g) H⟩).elim

theorem Overlap.unreached (g : u < j) (k : j < v) : ¬Reach j v :=
  fun R => g.ne (D.unique hreg (D.age.lo.trans g) k R).symm

theorem Overlap.before_top : v < t :=
  (D.inside.trans D.band.high).lt_of_ne fun e => D.stuck.no_top hreg (e ▸ D.high)

theorem Overlap.only (H : AnyMotion (o) d j) (l : v < j) (K : j ≤ c) (A : Age a u j) :
    False := by
  obtain ⟨s',M⟩ := H
  have D' : Overlap hreg q d a p c t δ u w j s' :=
    ⟨D.band,D.stuck,D.prior,D.first,D.low,M,D.lt.trans l,K,A⟩
  exact D'.empty hreg D.lt ‹v < j› ⟨_,D.high⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.clear
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.empty
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.unique
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.unreached
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.before_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.only
