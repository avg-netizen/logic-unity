import LogicUnity.CrossRepo.DotJointPinsReachLimitSourceStamp
import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleOutput
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitNonstepFrontier DotJointPinsReachLimitAllOriginFloor
open DotJointPinsReachLimitPlainTail DotJointPinsReachLimitPlainRows DotJointPinsReachLimitAncestralRestore
open DotJointPinsReachLimitOriginOrder
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ a c k : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
theorem earlier_child_row_at_noncofinal
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (AT : a ≤ t)
    (Child : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Na : ¬Step a) (Q : ¬ReachCofinal a a) : SourceRow (o) d a t δ := by
  obtain ⟨p,dp,P⟩ := reach_parent_of_gap hreg
    ((U.limit.reach hreg U.lt.le).2.lower M.choose_spec.1.le AT) M.choose_spec.1 Q
  obtain ⟨_,Ch⟩ := Child _ Ac Na _ (ChainActive.before hreg (.inr M) P.reach dp) P
  exact Ch.row

include hreg in
/-- The long row cannot move an occurrence of the input point on its
output side. It fixes the whole prefix through that point even if
the universal fixed-origin stamp fails. -/
theorem long_row_agrees_through_input_output
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (AT : a ≤ t)
    (Child : EarlierSourceTests (o) d c t δ) (Ac : a < c) (Na : ¬Step a)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (K : a ⋖ k) (KY : k < y n)
    (e : E n x y) (V : y n < δ) (s : i < n) (Y : y i = a) :
    ∀ m ≤ n, x m ≤ a → x m = y m := by
  classical
  have da := M.choose_spec.1
  have AY : d ≤ y i := da.le.trans_eq Y.symm
  have YT : y i ≤ t := Y.le.trans AT
  have R : Reach a (y i) := Y.symm ▸ reach_refl _
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra H
    have X := U.immediate hreg (QuietObstruction.exceptional hreg U e V s AY YT H).motion
    exact X.2 (Y.trans_lt K.lt) KY
  by_cases Q : ReachCofinal a a
  · have AJ : SourceRowsBefore (o) d a t δ := fun _ L M R => Rows _ L (no_step_of_reach R L) M
    have Marks (z) (Pin : PinnedFrom d z a) : Marked (Response n x y E E) (y n) z z := by
      have R' := reach_trans Pin.reach R
      obtain ⟨P,_⟩ := (AJ Pin.lt (Pin.above hreg M) Pin.reach e V s (reach_le R') YT R' Md).resolve_right
        (fun X => X.step.2 (Y.trans_lt K.lt) KY)
      exact P.here
    have Fall := all_origin_floor hreg Q U M AJ e V s R YT Md Marks
    have X := (e.shape.le _ s.le).trans_eq Y |>.antisymm Fall.1
    have MarkA : Marked (Response n x y E E) (y n) a a :=
      ⟨{y i},by simpa using e.shape.right _ _ s le_rfl,
        fun _ _ P I => (X.symm.trans ((P.pin _ s.le (I (Finset.mem_singleton_self _))).symm.trans
          (congrArg _ Y))).le⟩
    exact row_of_all_origin_mark hreg Q U M AJ e V s R YT Md ⟨MarkA,Marks⟩
  exact ((earlier_child_row_at_noncofinal hreg U M AT Child Ac Na Q e V s Y.ge YT R Md).resolve_right
    (fun X => X.step.2 (Y.trans_lt K.lt) KY)).2

include hreg in
/-- The safe successor cannot be a moved proper output. If a
cofinal root were unmarked, the first-mark argument would create
a direct pin to its inactive successor. -/
theorem row_agrees_through_safe_successor_output
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (KT : k ≤ t)
    (Child : EarlierSourceTests (o) d c t δ) (Ac : a < c) (Na : ¬Step a)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (K : a ⋖ k)
    (e : E n x y) (V : y n < δ) (s : i < n) (Y : y i = k) :
    ∀ m ≤ n, x m ≤ k → x m = y m := by
  classical
  have AT := K.le.trans KT
  have AY : d ≤ y i := (M.choose_spec.1.le.trans K.le).trans_eq Y.symm
  have YT : y i ≤ t := Y.le.trans KT
  have Rk := QuietObstruction.next hreg U M AT Na K
  have R : Reach a (y i) := Y.symm ▸ Rk
  have Safe := QuietObstruction.safe_succ hreg U M K KT
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra H
    exact Safe ⟨_,Y ▸ (QuietObstruction.exceptional hreg U e V s AY YT H).motion⟩
  have AJ : SourceRowsBefore (o) d a t δ := fun _ L M R => Rows _ L (no_step_of_reach R L) M
  have Earlier : EarlierSourceTests (o) d a t δ := fun _ L => Child _ (L.trans Ac)
  have Good (Row : SourceRow (o) d a t δ) : ∀ m ≤ n, x m ≤ k → x m = y m := by
    obtain ⟨P,Z⟩ := (Row e V s (reach_le R) YT R Md).resolve_right (fun H => Safe (Y ▸ H.active))
    exact source_agrees_through_next K e P Z
  by_cases Q : ReachCofinal a a
  · by_cases P : IncomingPin d a
    · obtain ⟨b,P⟩ := P
      rcases greatest_or_cofinal_origins hreg P with ⟨b,Pin,Max⟩|Cof
      · exact Good (greatest_origin_source_row_nonstep hreg Pin Max Q U M Earlier Rows)
      rcases cofinal_origin_row_or_interior_pin_nonstep hreg Cof Q U M Earlier Rows e V s YT R Md with Z|H|⟨w,k',aw,wy,_,_,Pin,_,_,_⟩
      · exact source_agrees_through_next K e Z.1 Z.2
      · exact (Safe (Y ▸ H.active)).elim
      have wk := wy.trans_eq Y
      have Eq := wk.antisymm (le_of_not_gt (K.2 aw))
      exact (Safe (Eq ▸ Pin.active hreg M aw)).elim
    have T := plain_tail_without_unique_sources hreg U AT M Q P Earlier
    exact Good (source_row_from_plain_tail hreg U T AJ M)
  exact Good (earlier_child_row_at_noncofinal hreg U M AT Child Ac Na Q)

#print axioms long_row_agrees_through_input_output
#print axioms row_agrees_through_safe_successor_output
end LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleOutput
