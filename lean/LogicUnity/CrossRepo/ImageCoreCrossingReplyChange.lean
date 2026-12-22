import LogicUnity.CrossRepo.ImageCoreCrossingVanishing

/-!
# First changes of the least reply and the height of an earlier escape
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

namespace LeastReplies
variable (s₀ : LeastReplies d p xs l x q f)
include s₀

include reg in
theorem erase_iff (qy : q ≤ y) (yd : y < d) (yz : y ≤ z) (zd : z < d) :
    f y < f z ↔ ¬Fact (extendPair xs l x (f y) ++ [z]) (l+1) := by
  have r := s₀.reply _ qy yd
  refine ⟨fun t k => t.not_ge (s₀.minimal _ (qy.trans yz) zd _
    ⟨answer_smaller s₀.toSingleEscape.len r.1 (fun _ i =>
      (s₀.reply_below s₀.cut s₀.above r _ i).trans_le (qy.trans yz)),k⟩),?_⟩
  intro t
  exact (s₀.increases reg qy yz zd).lt_of_ne (fun e =>
    t (e.symm ▸ (show Fact (extendPair xs l x (f z) ++ [z]) (l+1) from
      (s₀.reply _ (qy.trans yz) zd).2)))

include reg in
theorem change (qy : q ≤ y) (yd : y < d) :
    ∃ z, y < z ∧ z < d ∧ f y < f z ∧ (∀ u, y ≤ u → u < z → f y = f u) ∧
      Vanishes q z (extendPair xs l x (f y)) (l+1) := by
  obtain ⟨w,a,i,j⟩ := s₀.rises reg qy yd
  have r := s₀.reply _ qy yd
  obtain ⟨z,u,t,h⟩ := first_vanish reg s₀.cut (s₀.reply_below s₀.cut s₀.above r)
    qy a.le r.2 ((s₀.erase_iff reg qy yd a.le i).mp j)
  refine ⟨z,u,t.trans_lt i,(s₀.erase_iff reg qy yd u.le (t.trans_lt i)).mpr h.fails,?_,h⟩
  intro b yb bz
  have bd := bz.trans (t.trans_lt i)
  exact (s₀.increases reg qy yb bd).eq_of_not_lt fun m =>
    (s₀.erase_iff reg qy yd yb bd).mp m (h.holds _ (qy.trans yb) bz)

theorem jump (qy : q ≤ y) (yd : y < d)
    (u : ∀ z, q < z → z < d → ¬EscapeAt z p) :
    ∃ t, y ≤ t ∧ stepUp reg t < d ∧ f y = f t ∧ f t < f (stepUp reg t) ∧
      UnitLoss reg q t ∧ Cut t ∧ Cut (stepUp reg t) := by
  obtain ⟨z,i,j,g,w,v⟩ := s₀.change reg qy yd
  have n := s₀.suitable.2
  have hd : (extendPair xs l x (f y)).head? = some p := expand_head (by omega) s₀.head
  obtain h|⟨t,e,_,l,m,k⟩ := v.cases reg hd s₀.cut
  · exact (u z v.past j h.1).elim
  have yt := le_of_not_gt (fun h => e.2 h i)
  have tz : stepUp reg t = z := le_antisymm (le_of_not_gt ((cov_step reg t).2 e.1))
    (le_of_not_gt (e.2 (cov_step reg t).1))
  refine ⟨t,yt,tz.trans_lt j,w _ yt e.1,?_,l,m,tz.symm ▸ k⟩
  rwa [tz,← w _ yt e.1]

end LeastReplies

/-- Minimality of the roof is only required among escapes of
this head beyond the one fixed cut. -/
theorem first_escape_after (v : EscapeAt d p) (qd : q < d) :
    ∃ z, q < z ∧ z ≤ d ∧ EscapeAt z p ∧ ∀ y, q < y → y < z → ¬EscapeAt y p := by
  let V := {y | q < y ∧ EscapeAt y p}
  have i : d ∈ V := ⟨qd,v⟩
  let z := wellFounded_lt.min V ⟨_,i⟩
  have t : z ∈ V := wellFounded_lt.min_mem _ _
  exact ⟨z,t.1,wellFounded_lt.min_le i,t.2,fun _ u l m =>
    wellFounded_lt.not_lt_min V (show _ ∈ V from ⟨u,m⟩) l⟩

#print axioms LeastReplies.erase_iff
#print axioms LeastReplies.change
#print axioms LeastReplies.jump
#print axioms first_escape_after

end LogicUnity.CrossRepo.ImageCoreCofinalLift
