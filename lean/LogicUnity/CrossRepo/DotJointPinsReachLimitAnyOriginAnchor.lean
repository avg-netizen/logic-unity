import LogicUnity.CrossRepo.DotJointPinsReachLimitStrongAnchorCore
import LogicUnity.CrossRepo.DotJointPinsReachLimitPinnedAnchorRepair
import LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalAnchor
import LogicUnity.CrossRepo.DotJointPinsReachLimitFirstClassAnchor

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAnyOriginAnchor
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitWindow DotJointPinsReachLimitPivot DotJointPinsReachLimitClosure
open DotJointPinsReachLimitOriginOrder DotJointPinsReachLimitCofinalAnchor
open DotJointPinsReachLimitStopFrontier DotJointPinsReachLimitFirstClassAnchor
open DotJointPinsReachLimitOutgoingHorizon DotJointPinsReachLimitAnchorHorizon
open DotJointPinsReachLimitPinnedAnchorRepair
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p r j q t δ v l c : Ω}

open DotJointPinsReachLimitStrongAnchorCore

/-- When the strong anchor proof actually needs a stamp, one
proper origin suffices. Non-cofinality no longer singles out
the greatest origin as part of the obligation. -/
def AnyOriginAnchorSupply (z d p j : Ω) :=
  ∀ ⦃c r v⦄, SourcePivot d p c r → c ≤ j → r < v → v < c → AnyMotion z d v →
    IncomingPin d v →
    (¬ReachCofinal v v ∨ ¬(∃ m < v, ∀ a, PinnedFrom d a v → a ≤ m)) →
      ∃ b, PinnedFrom d b v ∧ ∀ k, v ⋖ k → RelativeStamp b r v k

include hreg in
theorem strong_anchors_from_any_origin_or_bounded_ancestry
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Stamps : AnyOriginAnchorSupply (o) d p j) :
    StrongAnchors (o) d p j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro c r v Pivot CJ Rv VC Act Ns
  have dr := D.low.trans Pivot.low
  have Aux : ∀ v, r < v → v < c → AnchorSubject (o) d p v →
      AnchoredBefore d r v j ∧ ∀ l, IsGreatest {z | Reach v z} l → AnchoredBefore d r l j := by
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro rv VC Subject
      have pj := Pivot.low.trans_lt rv
      have vj := VC.trans_le CJ
      have Rpv := A.reach.lower pj.le vj.le
      obtain ⟨L,_,Lj,Room⟩ := A.room pj vj
      have Old (a) (rA : r < a) (AV : a < v) (R : Reach a v) (M : AnyMotion (o) d a) :=
        ih _ AV rA (AV.trans VC) (.inl ⟨no_step_of_reach R AV,.inl (.inr M)⟩)
      by_cases M : AnyMotion (o) d v
      · by_cases Q : ReachCofinal v v
        · obtain ⟨l,Top⟩ := bounded_reach_top (Room v pj le_rfl)
          obtain ⟨cut,_,cv,Tail⟩ := final_top_class hreg Top
            (fun a g H w R => (Room _ g H _ R).trans Lj.le) pj
          obtain ⟨u,g,uv,Ru⟩ := Q _ (max_lt rv cv)
          have ru := (le_max_left _ _).trans_lt g
          have cu := (le_max_right _ _).trans_lt g
          have du := dr.trans_lt ru
          have Mu := (ChainActive.before hreg (.inr M) Ru du.le).resolve_left du.ne'
          have Hor := (Old _ ru uv Ru Mu).2 _ (Tail _ cu Ru)
          have An : AnchoredBefore d r v j := by
            by_cases Bound : ∃ m < v, ∀ a, PinnedFrom d a v → a ≤ m
            · exact cofinal_band_anchor_of_bounded_origins hreg U A B D.low Pivot CJ rv VC M Q Top Hor
                (fun _ L => Earlier _ (L.trans vj)) Rows (fun _ a b c d => (Old _ a b c d).1) Bound
            have Incoming : IncomingPin d v := by
              by_contra No
              exact Bound ⟨d,M.choose_spec.1,fun a A => (No ⟨a,A⟩).elim⟩
            obtain ⟨b,P,St⟩ := Stamps Pivot CJ rv VC M Incoming (.inr Bound)
            have rb := pivot_later_source hreg Pivot P rv VC
            obtain ⟨lb,Tb⟩ := bounded_reach_top (Room b (Pivot.low.trans_lt rb) P.lt.le)
            obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
            have Mb := P.above hreg M
            exact pinned_anchor_from_band_repair hreg U A B D.low Pivot CJ rv VC M P K Tb
              ((Old _ rb P.lt P.reach Mb).2 _ Tb) (fun _ L => Earlier _ (L.trans (P.lt.trans vj)))
              Rows (fun _ a b c d => (Old _ a b c d).1) (St k K)
          exact ⟨An,fun l' T' => ((Top.2 T'.1).antisymm' (T'.2 Top.1)) ▸ Hor⟩
        have Root : AnchoredBefore d r v j := by
          by_cases Pin : IncomingPin d v
          · obtain ⟨b,P,St⟩ := Stamps Pivot CJ rv VC M Pin (.inl Q)
            have rb := pivot_later_source hreg Pivot P rv VC
            obtain ⟨l,T⟩ := bounded_reach_top (Room b (Pivot.low.trans_lt rb) P.lt.le)
            obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
            have Mb := P.above hreg M
            have Old' := Old _ rb P.lt P.reach Mb
            exact pinned_anchor_from_band_repair hreg U A B D.low Pivot CJ rv VC M P K T (Old'.2 _ T)
              (fun _ L => Earlier _ (L.trans (P.lt.trans vj))) Rows
              (fun _ a b c d => (Old _ a b c d).1) (St k K)
          have Nv : ¬Step v := Subject.elim And.left (fun h => (Pin h.2).elim)
          obtain ⟨u,pu,P⟩ := reach_parent_of_gap hreg Rpv pj Q
          have Au := ChainActive.before hreg (.inr M) P.reach (D.low.trans pu)
          obtain ⟨l,Ch⟩ := Earlier _ vj Nv _ Au P
          exact plain_child_anchors_from_earlier hreg U A B Pivot rv VC CJ pu Au Ch Pin Earlier
            (fun _ a b c => (ih _ b a (b.trans VC) c).1)
        refine ⟨Root,?_⟩
        intro l Top
        rcases (reach_le (show Reach v l from Top.1)).eq_or_lt with rfl|V
        · exact Root
        by_cases E : ∃ a, r < a ∧ a < v ∧ Reach a v ∧ IsGreatest {z | Reach a z} l
        · obtain ⟨a,ra,av,R,T⟩ := E
          have da := dr.trans_lt ra
          have Ma := (ChainActive.before hreg (.inr M) R da.le).resolve_left da.ne'
          exact (Old _ ra av R Ma).2 _ T
        exact first_class_horizon_anchor hreg U A B Pivot CJ rv VC M Q Top V
          (fun _ a b c d => E ⟨_,a,b,c,d⟩) Root
          (fun _ L => Earlier _ (L.trans vj)) Rows Old
      have NS : ¬Step v := Subject.elim And.left (fun H => (M H.1).elim)
      obtain ⟨u,pu,Au,P⟩ := (Subject.resolve_right (fun H => M H.1)).2.resolve_left
        (fun X => X.elim (fun E => (dr.trans_lt rv).ne E.symm) M)
      obtain ⟨l,Ch⟩ := Earlier _ vj NS _ Au P
      have Pin : ¬IncomingPin d v := by
        rintro ⟨b,F⟩
        have bu := le_of_not_gt fun H => P.gap _ H F.lt F.reach
        exact M (F.active hreg (F.start hreg Au bu P.lt.le))
      have Root := plain_child_anchors_from_earlier hreg U A B Pivot rv VC CJ pu Au Ch Pin Earlier
        (fun _ a b c => (ih _ b a (b.trans VC) c).1)
      have lj := (Room v pj le_rfl l Ch.top.1).trans_lt Lj
      have Hor := Root.trans ((Ch.relative hreg U Au.low M).anchor d) rv.le lj
      exact ⟨Root,fun l' T' => ((Ch.top.2 T'.1).antisymm' (T'.2 Ch.top.1)) ▸ Hor⟩
  rcases Rv.eq_or_lt with rfl|Rv
  · exact ⟨r,VC.trans_le CJ,AnchorTest.base _ _⟩
  exact (Aux _ Rv VC (.inl ⟨Ns,Act⟩)).1

#print axioms strong_anchors_from_any_origin_or_bounded_ancestry
end LogicUnity.CrossRepo.DotJointPinsReachLimitAnyOriginAnchor
