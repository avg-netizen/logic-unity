import LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedShieldGlue
import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPinnedContinuation
import LogicUnity.CrossRepo.DotJointPinsAccumulationLeastCappedHigh

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPinnedShield

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationCappedNarrow DotJointPinsAccumulationCappedAncestry
open DotJointPinsAccumulationCappedTerminal DotJointPinsAccumulationCappedPinnedContinuation
open DotJointPinsAccumulationCappedDefect DotJointPinsAccumulationCappedPlateauTransfer
open DotJointPinsAccumulationCappedSeedDescent DotJointPinsAccumulationCappedMax
open DotJointPinsAccumulationPinnedShieldGlue
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationFrameRestore DotJointPinsAccumulationFrameShield DotJointPinsAccumulationGlue
open DotJointPinsAccumulationPlateauExactRoof DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationPinnedChild
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationPocketBelow

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w k h l c : Ω}

theorem capped_pinned_child_shield_glue (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (hc : h < c) (ct : c ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (Outside : CappedOutside d a h c δ)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) (P : CappedPocket d a w w δ)
    (S : SourceGeometry (o) d a w t δ l) (kl : k ≤ l) (lh : l ≤ h)
    (Shield : CappedShield d w l c t δ) : CappedShield d a l c t δ := by
  have ht := hc.le.trans ct
  have Stop (lt : l < t) := pinned_child_stops_glue hreg U S.parent S M P (Shield.stops lt)
  refine ⟨?_,Stop⟩
  intro n i x y e V ly Md si ax xl yc
  rcases lt_or_ge (x i) w with xw | wx
  · have da := M.choose_spec.1
    have wt := S.longer.le.trans S.bound
    have Wc := (Top.2 Pin.reach).trans_lt hc
    have B : RowBelowCap d a w t δ := by
      intro n i x y e V si yw yt R Md
      exact (capped_row_or_literal_roof hreg U Top hc ct C M Pr NP Good aw K Pin
        e V si R (yw.trans Wc) Md).resolve_right (fun E => yw.ne E.2)
    rcases le_or_gt (y i) h with yh | hy
    · have R := (show Reach a h from Top.1).lower (ax.trans (e.shape.le _ si.le)) yh
      have Mark := ((capped_row_or_literal_roof hreg U Top hc ct C M Pr NP Good aw K Pin
        e V si R yc Md).resolve_right (fun H => (kl.trans_lt ly).ne H.1.symm)).1
      exact covered_left_with_capped_ancestry hreg U M aw Wc.le ct Pin.reach Pr B NoExact P
        e V (S.longer.le.trans ly.le) si Md Mark ax xw
    exfalso
    have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (da.le.trans ax)) (xl.trans S.bound)
    have Y := lh.trans_lt hy
    have yY := e.shape.right _ _ si le_rfl
    have Fix : FixThrough d n x y := by
      by_contra N
      obtain ⟨A,AL,AT⟩ := Stop (Y.trans_le yt) ax xl Y yY
      obtain ⟨L,LL,LT⟩ := NoExact _ (aw.trans (S.longer.trans (Y.trans yY)))
      haveI : NoMaxOrder Ω := hreg.noMaxOrder
      obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder a
      have uw := le_of_not_gt (Uu.2 aw)
      have D := QuietObstruction.direct hreg U (M.choose_spec.trim Uu) (uw.trans wt)
      let T := {d,a,u,y i} ∪ (A ∪ L)
      have Sub : A ∪ L ⊆ T := Finset.subset_union_right
      obtain ⟨f,_,Q,df,_,R,Fy⟩ := rising_replies hreg U e V si
        (da.trans (aw.trans (S.longer.trans Y))) yt Md N T (by
          intro z m
          simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
          rcases m with (rfl|rfl|rfl|rfl)|m|m
          exacts [da.trans (aw.trans (S.longer.trans (Y.trans yY))),
            aw.trans (S.longer.trans (Y.trans yY)),uw.trans_lt (S.longer.trans (Y.trans yY)),
            yY,AL _ m,LL _ m])
      have Fa := (AT (Finset.subset_union_left.trans Sub) Q R).lt_of_ne
        (LT (Finset.subset_union_right.trans Sub) Q)
      have An := Pr _ df Fa (R.lower Fa.le ax)
      have Map := D.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have Fd := Q.mono _ (by simp [T]) _ (by simp [T]) da
      have Fx := ((Q.mono _ (by simp [T]) _ (by simp [T]) (aw.trans (S.longer.trans Y))).trans_eq Fy).trans xw
      exact capped_ancestor_no_pin hreg U df An (Fx.trans Wc) ct ⟨df,Fd,_,Map⟩
    exact Outside e V si ax (xl.trans lh) hy yc Md Fix
  exact Shield.fixed e V ly Md si wx xl yc

/-- A good pinned-child shield either conflicts with the bad plateau
at the same horizon, or seals the whole skipped component past the pin. -/
theorem capped_pinned_bad_or_sealed (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (hc : h < c) (ct : c ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (Outside : CappedOutside d a h c δ)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) (P : CappedPocket d a w w δ)
    (S : SourceGeometry (o) d a w t δ l) (kl : k ≤ l) (lh : l ≤ h)
    (Lev : PrefixLevel a l) (Bad : ¬CappedShield d a h c t δ) :
    (¬CappedShield d w l c t δ) ∨ (l < h ∧ CappedThrough d a l c δ) := by
  classical
  by_cases H : CappedShield d w l c t δ
  · have Parent := capped_pinned_child_shield_glue hreg U Top hc ct C M Pr NP Good NoExact Outside
      aw K Pin P S kl lh H
    have L := lh.lt_of_ne fun E => Bad (E ▸ Parent)
    refine .inr ⟨L,aw.trans S.longer,lh.trans_lt hc,Lev,?_,Parent.stops ((lh.trans_lt hc).trans_le ct),Parent.fixed⟩
    intro u z au ul R
    rcases lt_or_ge u w with uw | wu
    · exact (P.closed au uw R).le.trans S.longer.le
    exact S.top.2 (reach_trans ((show Reach w l from S.top.1).lower wu ul) R)
  exact .inl H


#print axioms capped_pinned_child_shield_glue
#print axioms capped_pinned_bad_or_sealed
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPinnedShield
