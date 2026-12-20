import LogicUnity.CrossRepo.JointPinsClosureNonmovingTest
import LogicUnity.CrossRepo.JointPinsClosureMarkerCompress

/-!
# Rigid starts along a reach and their closure under limits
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


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

/-- No proper motion out of j lands on an earlier start reaching j. -/
def PathRigid (z j : Ω) :=
  ∀ ⦃x⦄, Reach x j → ¬AnyMotion z x j

theorem InputRigid.path (I : InputRigid z' j) : PathRigid z' j :=
  fun _ _ M => I _ _ M.choose_spec

theorem PathRigid.floor (I : PathRigid (o) j) (R : Reach j b)
    (M : Motion (o) a p b) (Q : Reach p b) : j ≤ p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,H⟩ := exists_covBy_of_noMaxOrder j
  exact le_of_not_gt fun h =>
    I (Q.lower h.le (reach_le R)) ⟨_,pull_reach hreg M R h H⟩

theorem path_rigid_limit (L : ∀ z < j, ∃ x, z < x ∧ Reach x j ∧ PathRigid (o) x) :
    PathRigid (o) j := by
  rintro x R ⟨s,M⟩
  obtain ⟨_,g,V,I⟩ := L _ M.1
  exact g.not_ge (I.floor hreg V M R)

theorem path_rigid_next (I : PathRigid (o) d) (R : Reach d j)
    (N : ¬AnyMotion (o) d j)
    (B : ∀ z, d < z → z < j → Reach z j → AnyMotion (o) d z) : PathRigid (o) j := by
  rintro x Q M
  rcases (I.floor hreg R M.choose_spec Q).eq_or_lt with rfl|h
  · exact N M
  exact N (moves_chain hreg (B _ h M.choose_spec.1 Q) M)

theorem first_path_rigid (I : PathRigid (o) d) (R : Reach d j)
    (g : d < j) (N : ¬AnyMotion (o) d j) :
    ∃ w, d < w ∧ Reach w j ∧ PathRigid (o) w ∧
      ∀ z, d < z → z < w → Reach z w → AnyMotion (o) d z := by
  obtain ⟨w,⟨h,T,B⟩,W⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | d < w ∧ Reach w j ∧ ¬AnyMotion (o) d w} ⟨_,g,reach_refl _,N⟩
  have P (z) (l : d < z) (r : z < w) (V : Reach z w) : AnyMotion (o) d z :=
    Classical.byContradiction fun H => W _ ⟨l,reach_trans V T,H⟩ r
  exact ⟨_,h,T,path_rigid_next hreg I (R.lower h.le (reach_le T)) B P,P⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.InputRigid.path
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathRigid.floor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.path_rigid_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.path_rigid_next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_path_rigid
