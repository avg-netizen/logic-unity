import LogicUnity.CrossRepo.JointPinsClosurePathBlock
import LogicUnity.CrossRepo.JointPinsClosureQuietTest

/-!
# Uniqueness and the next rigid start on the same path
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
variable (D : PathBlock (botElem hreg) d a t)
include D

theorem PathBlock.part (R : Reach j t) (g : d ≤ j) (h : j ≤ a)
    (I : PathRigid (o) j) : d = j :=
  g.eq_or_lt.resolve_right fun k =>
    I (D.start.lower k.le (reach_le R)) (D.last.inside hreg R k h)

theorem PathBlock.next (G : a < t) :
    ∃ w, a < w ∧ Reach w t ∧ PathRigid (o) w ∧
      ∀ z, a < z → z < w → ¬Reach z w := by
  obtain ⟨w,⟨g,V⟩,U⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | a < w ∧ Reach w t} ⟨t,G,reach_refl _⟩
  refine ⟨_,g,V,?_,fun _ l r A => U _ ⟨l,reach_trans A V⟩ r⟩
  refine path_rigid_next hreg D.root (D.start.lower (D.last.lower.trans g.le)
    (reach_le V)) (fun M => g.not_ge (D.last.greatest _ V M)) ?_
  intro z b h T
  have R := reach_trans T V
  exact D.last.inside hreg R b (le_of_not_gt fun p => U _ ⟨p,R⟩ h)

theorem PathBlock.strict (Y : PathBlock (o) j k t) (g : d < j) : a < j :=
  lt_of_not_ge fun h => g.ne (D.part hreg Y.start g.le h Y.root)

theorem PathBlock.unique (Y : PathBlock (o) j k t)
    (L : j ≤ a) (H : d ≤ k) : d = j ∧ a = k := by
  have e := le_antisymm (le_of_not_gt fun h => H.not_gt (Y.strict hreg D h))
    (le_of_not_gt fun h => L.not_gt (D.strict hreg Y h))
  subst j
  have same {u v} (A : MovingMaximum (o) d u t) (B : MovingMaximum (o) d v t) : u ≤ v :=
    A.lower.eq_or_lt.elim (fun e => e.ge.trans B.lower)
      (fun h => B.greatest _ A.reaches (A.moves h))
  exact ⟨rfl,(same D.last Y.last).antisymm (same Y.last D.last)⟩

theorem PathBlock.quiet (T : Region q t δ) (g : q ≤ d) (L : QuietRoof q d)
    (h : ∀ l ≤ t, ∀ k, l ⋖ k → k < δ) : QuietRoof q a := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases D.last.lower.eq_or_lt with rfl|G
  · exact L
  obtain ⟨_,M⟩ := D.last.moves G
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder a
  have V := reach_le D.last.reaches
  exact T.pass_quiet hreg (M.trim H).2 (h _ V _ H) (i:=1) (by decide)
    (g.trans G.le) V L

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.part
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.strict
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.unique
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.quiet
