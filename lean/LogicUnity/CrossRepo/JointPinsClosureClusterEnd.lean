import LogicUnity.CrossRepo.JointPinsClosureClusterUniversal

/-!
# The first moving accumulation admits direct pins only at its reach endpoint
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

include hreg in
theorem NoMovingCluster.row (N : NoMovingCluster (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) (M : AnyMotion (o) d v) (K : v < j) (X : ¬Step v) :
    RowGuard d v t δ := by
  have g := M.choose_spec.1
  have L := (U.limit.reach hreg U.lt.le).2.lower g.le (K.le.trans B)
  obtain ⟨p,G,T⟩ := reach_parent_of_gap hreg L g (N _ K M)
  obtain ⟨_,D⟩ := N.nodes hreg U J B _ K X _
    (ChainActive.before hreg (Or.inr M) T.reach G) T
  exact D.row

include hreg in
theorem RowGuard.no_direct (D : RowGuard d j t δ) (U : QuietObstruction q d t δ)
    (g : d < j) (h : j < w) (b : w ≤ t) (T : DirectPin j w k) : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,B⟩ := exists_covBy_of_noMaxOrder w
  have X := (T.motion g h).trim B
  have V := U.room b B
  have M := QuietObstruction.anchored hreg U le_rfl X V b
  exact h.ne ((D X.2 V (i:=1) (by decide) h.le b T.reach M).2 1 (by decide) le_rfl)

/-- The first accumulation of moving starts can support a strict direct
pin only if the pin's roof is at least as high as every reached point. -/
def EndPin (j : Ω) :=
  ∀ ⦃w k l⦄, DirectPin j w k → j < w → Reach j l → l ≤ k

include hreg in
theorem NoMovingCluster.endPin (N : NoMovingCluster (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) (M : AnyMotion (o) d j) : EndPin j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro w k l T h R
  apply le_of_not_gt
  intro L
  have g := M.choose_spec.1
  have z := (T.motion g h).hi
  obtain ⟨a,W⟩ := exists_covBy_of_noMaxOrder j
  have b := le_of_not_gt (W.2 h)
  have A := QuietObstruction.direct hreg U (M.choose_spec.trim W) ((b.trans z.le).trans
    (L.le.trans (U.base.top.2 (reach_trans
      (Reach.lower U.base.top.1 (U.limit.1.trans g).le B) R))))
  let G : Finset Ω := {d,j,a,w,k}
  obtain ⟨f,P⟩ := R.respond G (by
    intro v r
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with rfl|rfl|rfl|rfl|rfl
    exacts [g.trans (h.trans (z.trans L)),h.trans (z.trans L),b.trans_lt (z.trans L),z.trans L,L])
  have D : d ∈ G := by simp [G]
  have Y : j ∈ G := by simp [G]
  have Z : w ∈ G := by simp [G]
  have Q : PosCopy j j G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have X := A.map Q D Y (by simp [G])
  have m := P.mono _ D _ Y g
  rw [Q.fix _ D g] at X m
  have Y' := X.motion ((botElem_le hreg _).trans_lt U.limit.1) m
  have H := T.map Q Y Z (by simp [G])
  have a' := P.mono _ Y _ Z h
  have E := N.row hreg U J B ⟨_,Y'⟩ (Q.bound _ Y) (no_step_of_reach H.reach a')
  exact E.no_direct hreg U m a' ((Q.bound _ Z).le.trans B) H

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.NoMovingCluster.row
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.no_direct
#print axioms LogicUnity.CrossRepo.JointPinsClosure.NoMovingCluster.endPin
