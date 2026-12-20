import LogicUnity.CrossRepo.JointPinsClosureClusterSparse

/-!
# An isolated moving limit can only pin its next reach child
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
theorem IsolatedCluster.endPin (N : IsolatedCluster (o) d j)
    (U : QuietObstruction q d t δ)
    (B : j ≤ t) (M : AnyMotion (o) d j) : EndPin j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,u,N⟩ := N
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
  let G : Finset Ω := {d,j,a,w,k,p}
  obtain ⟨f,P⟩ := R.respond G (by
    intro v r
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [g.trans (h.trans (z.trans L)),h.trans (z.trans L),b.trans_lt (z.trans L),z.trans L,L,u.trans (h.trans (z.trans L))])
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
  have P' : p ∈ G := by simp [G]
  exact N _ ((Q.fix _ P' u).symm.trans_lt (Q.mono _ P' _ Y u))
    (Q.bound _ Y) ⟨_,Y'⟩ (H.cofinal a')

include hreg in
theorem EndPin.parent (E' : EndPin j) (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d j) (D : DirectPin j w k) (h : j < w) (B : w ≤ t) :
    ReachParent j w := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ⟨h,D.reach,?_⟩
  intro v g b R
  obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder v
  have T := D.pull R g A
  have Y := (le_of_not_gt (A.2 b)).antisymm (E' T g D.reach)
  subst a
  exact QuietObstruction.safe_succ hreg U (T.active hreg M g) A B (D.active hreg M h)

theorem EndPin.short (E' : EndPin j) (D : DirectPin j w k)
    (h : j < w) (A : w ⋖ u) (R : Reach w v) : v ≤ u :=
  E' (D.pull (reach_refl _) h A) h (reach_trans D.reach R)

include hreg in
theorem EndPin.map_lower (E' : EndPin j) (D : DirectPin j w k)
    (h : j < w) (A : w ⋖ u) (R : Reach j u)
    (P : PosCopy s' b F f) (J : j ∈ F) (W : w ∈ F) (K : k ∈ F)
    (X : f j = j) : w ≤ f w := by
  haveI : NoMaxOrder Ω := by
    exact hreg.noMaxOrder
  have T := D.map P J W K
  have g := P.mono _ J _ W h
  rw [X] at T g
  obtain ⟨r,Y⟩ := exists_covBy_of_noMaxOrder (f w)
  exact le_of_not_gt fun l => A.lt.not_ge
    ((E' (T.pull (reach_refl _) g Y) g R).trans (le_of_not_gt (Y.2 l)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.IsolatedCluster.endPin
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EndPin.parent
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EndPin.short
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EndPin.map_lower
