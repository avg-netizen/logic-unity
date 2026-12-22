import LogicUnity.CrossRepo.ImageCoreCrossingSpan
import LogicUnity.CrossRepo.ImageCoreCofinalLiftAlternatives

/-!
# The signed obstruction, if any, must mark the positive core itself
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

theorem TailSplit.only (h : TailSplit reg d) (v : D ≤ d) : d = D := by
  refine v.eq_of_not_lt (fun t => ?_) |>.symm
  obtain ⟨_,_,k⟩ := h.holes reg t
  exact (cut_limit_D reg).no_holes reg k

theorem no_later : ¬LaterMark reg d :=
  fun h => h.above.ne' (h.split.only reg h.above.le)

theorem move_exact : CofinalSignedCopy reg D ↔ MoveFirst reg :=
  ⟨move_of_cofinal reg,fun u => cofinal_of_move reg u
    (Or.inr (Or.inr (Or.inr fun _ _ => (cut_limit_D reg).no_holes reg)))⟩

theorem mark_exact : ¬CofinalSignedCopy reg D ↔ Marked reg D := by
  rw [move_exact,move_first_iff,not_not]

theorem mark_of_high_loss (v : HighLoss D F G) : Marked reg D :=
  (mark_exact reg).mp fun h => (cofinal_iff_no_high_loss reg).mp h _ _ v

theorem signed_move : D = K ↔
    MoveFirst reg ∧ ∀ p < D, ¬EscapeAt D p := by
  rw [signed_exact,move_exact]

theorem move_of_equal (e : S = D) : MoveFirst reg :=
  move_of_cofinal reg (e ▸ signed_stage_cofinal reg)

theorem marked_after (t : Marked reg D) : D < S :=
  (positive_le_signed reg).lt_of_ne fun e =>
    (move_first_iff reg).mp (move_of_equal reg e.symm) t

#print axioms TailSplit.only
#print axioms no_later
#print axioms move_exact
#print axioms mark_exact
#print axioms mark_of_high_loss
#print axioms signed_move
#print axioms marked_after

end LogicUnity.CrossRepo.ImageCoreCofinalLift
