import LogicUnity.CrossRepo.JointPinsClosureRootGuardFix

/-!
# A finite test at the last point of a reach containing exceptional motions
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
variable (U : QuietObstruction q d t δ) (D : RootGuard (botElem hreg) d j k l)
include U D

/-- At the last point of a reach it suffices to bound the image of d
by the protected threshold. No limit on the number of motions is used. -/
def GuardTest (d j k l : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ l) ∧
    ∀ F, A ⊆ F → ∀ s f, PosCopy s d F f → j ≤ f j → f d ≤ k → l ≤ f l

theorem RootGuard.last_test (W' : l ≤ t) (h : k ≤ l)
    (R : IsGreatest {z | Reach j z} l) : GuardTest d j k l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have nz := ((botElem_le hreg _).trans_lt U.limit.1).trans_le D.low
  obtain ⟨p,C'⟩ := exists_covBy_of_noMaxOrder l
  classical
  obtain ⟨A,B,T⟩ := max_level hreg nz R
  let G := {o,d,j,k,l} ∪ A
  have O : o ∈ G := by simp [G]
  have E : d ∈ G := by simp [G]
  have J : j ∈ G := by simp [G]
  have K : k ∈ G := by simp [G]
  have V : l ∈ G := by simp [G]
  have Y (z) (m : z ∈ G) : z ≤ l := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,D.low.trans (D.finite.le.trans h),D.finite.le.trans h,h,le_rfl,B _ m]
  refine ⟨G,Y,?_⟩
  intro F I s f P X H'
  have L' : f d ≤ k := H'
  have Q := P.restrict I
  have M := D.raise Q.mono J K X
  by_contra! L
  have N (z) (m : z ∈ G) : f z < l := (Y _ m).eq_or_lt.elim
    (fun e => (congrArg f e).trans_lt L) (fun g => (Q.mono _ m _ V g).trans L)
  have W : PosCopy s k G (restoreThrough k f) := by
    refine ⟨restore_order Q.mono K M,fun _ _ g => if_pos g.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z k with g|g
      · exact (show restoreThrough k f z = z from if_pos g).trans_lt
          (g.trans_lt (M.trans_lt (Q.bound _ K)))
      exact (show restoreThrough k f z = f z from if_neg g.not_ge).trans_lt (Q.bound _ m)
    intro n x y e m
    have b := (m _ le_rfl).2
    exact D.keep hreg U W' e m Q O E J K X L' (Y _ b) (N _ b).le
      ((Y _ b).trans_lt C'.lt) (D.fix_below hreg U W' _ (fun _ v => C'.le_of_lt v))
  have Z := T _ (fun _ m => by simp [G,m]) _ _ _ W
    (fun _ _ g => if_pos (g.trans D.finite.le))
  rcases h.eq_or_lt with rfl|h
  · exact L.not_ge M
  exact L.not_ge (Z.trans_eq (show restoreThrough k f l = f l from if_neg h.not_ge))

omit U D in
theorem GuardTest.block (T : GuardTest d j k l) (H : d ≤ k) :
    BlockThrough d j l l := by
  obtain ⟨A,B,T⟩ := T
  exact ⟨A,B,fun _ i _ _ P D J => T _ i _ _ P J (D.le.trans H)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootGuard.last_test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardTest.block
