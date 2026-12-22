import LogicUnity.CrossRepo.JointPinsClosureInputGuard

/-!
# Rigidity of a row marked at both roots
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
variable (D : FirstInput (botElem hreg) d b j) (B : j ≤ t)
include hreg U J D B

theorem FirstInput.fixed (e : E n x y) (V : y n < δ) (s : i < n)
    (Y : y i = j) (M : Marked (Response n x y E E) (y n) d d)
    (P : Marked (Response n x y E E) (y n) b b) :
    ∀ m ≤ n, x m < j → x m = y m := by
  have Z := D.escape hreg U J B Y P (p:=j)
  have T := D.limit
  have L := Y.le.trans B
  intro m r h
  by_cases Q : ReachCofinal j j
  · obtain ⟨a,g,k,R⟩ := Q _ (max_lt T.lt h)
    have X := D.prior_row hreg U J B k R ((le_max_left _ _).trans g.le)
    have G := (X e V s (k.le.trans_eq Y.symm) L (Y.symm ▸ R) M).resolve_right
      (D.escape hreg U J B Y P)
    exact G.2 _ r ((le_max_right _ _).trans g.le)
  obtain ⟨a,g,A⟩ := reach_parent_of_gap hreg T.reach T.lt Q
  have H := T.predecessor hreg D.moves g A.lt A.reach
  obtain ⟨_,C'⟩ := (D.prior.source_window hreg U J B A (.inr H)).finish hreg U J T.no_step
  exact ((C'.row e V s Y.ge L (Y.symm ▸ reach_refl _) M).resolve_right Z).2 _ r h.le

theorem FirstInput.equal (e : E n x y) (V : y n < δ) (s : i < n)
    (Y : y i = j) (K : j ⋖ y n) (M : Marked (Response n x y E E) (y n) d d)
    (P : Marked (Response n x y E E) (y n) b b) :
    ∀ m ≤ n, x m = y m := by
  have X := D.fixed hreg U J B e V s Y M P
  have W : j ≤ x i := le_of_not_gt fun h => h.ne ((X i s.le h).trans Y)
  intro m r
  rcases r.eq_or_lt with rfl|r
  · exact (e.shape.le _ le_rfl).eq_or_lt.resolve_right
      (K.2 (W.trans_lt (e.shape.left _ _ s le_rfl)))
  have h := (e.shape.le _ r.le).trans (K.le_of_lt (e.shape.right _ _ r le_rfl))
  rcases h.eq_or_lt with h|h
  · exact (e.shape.le _ r.le).antisymm
      ((K.le_of_lt (e.shape.right _ _ r le_rfl)).trans_eq h.symm)
  exact X _ r.le h

theorem FirstInput.cases (e : E n x y) (V : y n < δ) (s : i < n)
    (Y : y i = j) (K : j ⋖ y n) :
    RootException (o) d n x y i ∨ RootException d b n x y i ∨ ∀ m ≤ n, x m = y m := by
  by_cases M : Marked (Response n x y E E) (y n) d d
  · by_cases P : Marked (Response n x y E E) (y n) b b
    · exact .inr (.inr (D.equal hreg U J B e V s Y K M P))
    have A := D.root hreg U J B
    have X := ClearLimits.spine_stop hreg
      (show ClearLimits (o) d b from fun _ h => D.clear hreg U J B _ (h.trans D.limit.lt))
      U A.bound D.moves A.cofinal
    exact .inr (.inl (A.exception hreg U X e V s (D.limit.lt.le.trans_eq Y.symm)
      (Y.le.trans B) (Y.symm ▸ D.limit.reach) M P).2)
  exact .inl (QuietObstruction.exceptional hreg U e V s
    ((D.moves.choose_spec.1.trans D.limit.lt).le.trans_eq Y.symm) (Y.le.trans B) M)

#print axioms FirstInput.fixed
#print axioms FirstInput.equal
#print axioms FirstInput.cases

end LogicUnity.CrossRepo.JointPinsClosure
