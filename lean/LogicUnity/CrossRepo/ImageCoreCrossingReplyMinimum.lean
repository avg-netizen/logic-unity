import LogicUnity.CrossRepo.ImageCoreCrossingReplyLoss

/-!
# The pointwise least replies to one escaping request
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

structure LeastReplies (d p : Ω) (xs : List Ω) (l : ℕ) (x q : Ω) (f : Ω → Ω) : Prop
    extends SingleEscape d p xs l x where
  cut : Cut q
  above : p < q
  room : q < d
  reply : ∀ y, q ≤ y → y < d → Reply y xs l [x] [f y]
  minimal : ∀ y, q ≤ y → y < d → ∀ b, Reply y xs l [x] [b] → f y ≤ b

include reg in
theorem SingleEscape.least_replies (s : SingleEscape d p xs l x) (c : Cut q)
    (i : p < q) (j : q < d) : ∃ f, LeastReplies d p xs l x q f := by
  classical
  let V (y : Ω) := {b | Reply y xs l [x] [b]}
  let f (y : Ω) := if n : (V y).Nonempty then wellFounded_lt.min (V y) n else x
  have r (y) (m : q ≤ y) (t : y < d) : f y ∈ V y ∧ ∀ b ∈ V y, f y ≤ b := by
    have n : (V y).Nonempty := s.each reg c i m t
    rw [show f y = _ from dif_pos n]
    exact ⟨wellFounded_lt.min_mem _ _,fun _ e => wellFounded_lt.min_le e⟩
  exact ⟨f,s,c,i,j,fun _ m t => (r _ m t).1,fun _ m t => (r _ m t).2⟩

namespace LeastReplies
variable (s₀ : LeastReplies d p xs l x q f)
include s₀

theorem below (qy : q ≤ y) (yd : y < d) : f y < q :=
  s₀.reply_cut s₀.cut s₀.above (s₀.reply y qy yd)

include reg

theorem increases (qy : q ≤ y) (yz : y ≤ z) (zd : z < d) : f y ≤ f z :=
  s₀.minimal y qy (yz.trans_lt zd) _
    (s₀.descend reg s₀.cut s₀.above qy yz (s₀.reply _ (qy.trans yz) zd))

theorem rises (qy : q ≤ y) (yd : y < d) :
    ∃ z, y < z ∧ z < d ∧ f y < f z := by
  obtain ⟨w,i,t⟩ := s₀.gone (f y)
  obtain ⟨z,v,e,_⟩ := s₀.often.above (max_lt i yd)
  obtain ⟨wz,yz⟩ := max_lt_iff.mp e
  exact ⟨_,yz,v,(s₀.increases reg qy yz.le v).lt_of_ne (fun h =>
    t z wz v (h.symm ▸ s₀.reply _ (qy.trans yz.le) v))⟩

theorem jump_loss (qy : q ≤ y) (yz : y ≤ z) (zd : z < d) (k : f y < f z) :
    ∃ t, y ≤ t ∧ t < z ∧ UnitLoss reg q t ∧ Cut t := by
  have u : ¬Local q y z := by
    intro w
    exact k.not_ge (s₀.minimal _ (qy.trans yz) zd _
      (s₀.transport s₀.cut s₀.above qy yz w (s₀.reply _ qy (yz.trans_lt zd))))
  obtain ⟨t,h,i,a⟩ := ImageCoreCrestNextLoss.exists_unitLoss_of_not_local reg u
  exact ⟨_,h,i,a,Cut.unit_after reg s₀.cut a (qy.trans h)⟩

end LeastReplies

#print axioms SingleEscape.least_replies
#print axioms LeastReplies.increases
#print axioms LeastReplies.rises
#print axioms LeastReplies.jump_loss

end LogicUnity.CrossRepo.ImageCoreCofinalLift
