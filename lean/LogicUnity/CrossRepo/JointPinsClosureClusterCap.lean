import LogicUnity.CrossRepo.JointPinsClosureClusterEndpoint
import LogicUnity.CrossRepo.JointPinsClosureClusterShared

/-!
# A strict direct pin cannot have the last reached point as input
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
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
include U D hreg

omit U in
theorem GuardLimit.at_common (H : SharedReach d j a l) : Reach j l := by
  have Q : ReachCofinal j l := by
    intro z b
    obtain ⟨v,g,h,R⟩ := D.cofinal _ (max_lt D.low b)
    exact ⟨_,(le_max_right _ _).trans_lt g,h,H.common _ ((le_max_left _ _).trans_lt g) h R⟩
  exact Q.closed hreg D.low (H.top.2 H.to_limit)

theorem GuardLimit.protect_last (M : AnyMotion (o) d j) (H : SharedReach d j a l) :
    ∃ b k, d < b ∧ b < j ∧ b ⋖ k ∧ GuardTest d b k l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,g,h,R,Y⟩ := D.tail _ H.below
  have u := H.above.trans g
  have R' : IsGreatest {v | Reach b v} l :=
    ⟨H.common _ u h R,fun _ Q => H.sub g.le h.le Q⟩
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder b
  have W := le_of_not_gt (K.2 h)
  have L := H.top.2 H.to_limit
  have V := U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D.low).le D.bound)
    (D.at_common hreg H))
  have T := Y.restrict u.le (show Reach b l from R'.1) (V.trans_lt U.base.bound) V (.inr K)
    (QuietObstruction.safe_succ hreg U ⟨_,pull_reach hreg M.choose_spec R u K⟩ K
      (W.trans D.bound))
  exact ⟨_,_,u,h,K,T.last_test hreg U V (W.trans L) R'⟩

theorem GuardLimit.direct_reach (M : AnyMotion (o) d j) (T : DirectPin j w k)
    (h : j < w) (K : w ⋖ k) : Reach j k := by
  classical
  obtain ⟨a,l,H,V⟩ := D.shared U
  obtain ⟨b,u,g,r,B,A,L,Y⟩ := D.protect_last hreg U M H
  have R := D.at_common hreg H
  have Z := H.top.2 (reach_trans H.to_limit T.reach)
  rcases Z.eq_or_lt with rfl|z
  · let G := {d,b,w} ∪ A
    obtain ⟨f,P⟩ := E.respond T G (by
      intro v m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl)|m
      exacts [D.low.trans (h.trans K.lt),r.trans (h.trans K.lt),K.lt,(L _ m).trans_lt K.lt])
    have Q : PosCopy k j G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
    have W : w ∈ G := by simp [G]
    have X : f w = j := P.pin 0 (by decide) W
    have Q' : PosCopy k d G f := ⟨Q.mono,fun _ m h => Q.fix _ m (h.trans D.low),Q.bound,Q.keep⟩
    have A' := Y G (fun _ m => by simp [G,m]) _ f Q'
      (Q.fix _ (by simp [G]) r).ge ((Q.fix _ (by simp [G]) D.low).le.trans (g.le.trans B.le))
    exact (h.not_ge (A'.trans X.le)).elim
  exact R.lower (h.le.trans K.le) (le_of_not_gt (K.2 z))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.at_common
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.protect_last
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.direct_reach
