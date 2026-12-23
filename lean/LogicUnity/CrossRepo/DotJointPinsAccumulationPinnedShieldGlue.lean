import LogicUnity.CrossRepo.DotJointPinsAccumulationPinFork

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedShieldGlue

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationFrameRestore DotJointPinsAccumulationFrameShield DotJointPinsAccumulationGlue
open DotJointPinsAccumulationPlateauExactRoof DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationPinnedChild
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationPocketBelow

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w k h l : Ω}

theorem pinned_child_stops_glue (U : QuietObstruction q d t δ)
    (Pa : ReachParent a w) (S : SourceGeometry (o) d a w t δ l)
    (M : AnyMotion (o) d a) (P : CappedPocket d a w w δ)
    (Stop : FrameStops d w l) : FrameStops d a l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v j z av vl lj jz
  rcases lt_or_ge v w with vw | wv
  · exact P.stop av vw (S.longer.le.trans lj.le) (.inl jz)
  obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder a
  have da := M.choose_spec.1
  have uw := le_of_not_gt (Uu.2 Pa.lt)
  have A := QuietObstruction.direct hreg U (M.choose_spec.trim Uu)
    (uw.trans (S.longer.le.trans S.bound))
  let F : Finset Ω := {d,a,u}
  have FL (x : Ω) (m : x ∈ F) : x < z := by
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [da.trans (Pa.lt.trans (S.longer.trans (lj.trans jz))),
      Pa.lt.trans (S.longer.trans (lj.trans jz)),uw.trans_lt (S.longer.trans (lj.trans jz))]
  obtain ⟨B,BL,BT⟩ := Stop wv vl lj jz
  refine ⟨F ∪ B,fun x m => (Finset.mem_union.mp m).elim (FL x) (BL x),?_⟩
  intro T b f I Q R
  by_contra! Df
  have W : w ≤ f d := le_of_not_gt fun L => Pa.gap _ Df L (R.lower L.le wv)
  have H := le_antisymm (BT (Finset.subset_union_right.trans I) Q R) W
  have dF := I (show d ∈ F ∪ B by simp [F])
  have aF := I (show a ∈ F ∪ B by simp [F])
  have uF := I (show u ∈ F ∪ B by simp [F])
  exact Pa.no_cofinal (H ▸ (A.map Q dF aF uF).cofinal (Q.mono _ dF _ aF da))

theorem pinned_child_shield_glue (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (Outside : OutsideGuard d a h δ)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) (P : CappedPocket d a w w δ)
    (S : SourceGeometry (o) d a w t δ l) (kl : k ≤ l) (lh : l ≤ h)
    (Shield : FrameShield d w l t δ) : FrameShield d a l t δ := by
  have Stop (lt : l < t) := pinned_child_stops_glue hreg U S.parent S M P (Shield.stops lt)
  refine ⟨?_,Stop⟩
  intro n i x y e V ly Md si ax xl
  rcases lt_or_ge (x i) w with xw | wx
  · have da := M.choose_spec.1
    have wt := S.longer.le.trans S.bound
    have B := plateau_row_inside_cap hreg U Top ht C M Pr NP Good aw K Pin
    rcases le_or_gt (y i) h with yh | hy
    · have R := (show Reach a h from Top.1).lower (ax.trans (e.shape.le _ si.le)) yh
      have Mark := ((plateau_row_or_literal_roof hreg U Top ht C M Pr NP Good aw K Pin
        e V si R (yh.trans ht) Md).resolve_right (fun H => (kl.trans_lt ly).ne H.1.symm)).1
      exact capped_cover_fixes_left_with_plateau_mark hreg U M aw wt Pin.reach Pr B NoExact P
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
      exact plain_root_has_no_outpin hreg U df An Fd Fx wt Map.reach ⟨df,Fd,_,Map⟩
    exact Outside e V si ax (xl.trans lh) hy Md Fix
  exact Shield.fixed e V ly Md si wx xl

/-- A good pinned-child shield either conflicts with the bad plateau
at the same horizon, or seals the whole skipped component past the pin. -/
theorem pinned_child_bad_or_sealed (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (Outside : OutsideGuard d a h δ)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) (P : CappedPocket d a w w δ)
    (S : SourceGeometry (o) d a w t δ l) (kl : k ≤ l) (lh : l ≤ h)
    (Lev : PrefixLevel a l) (Bad : ¬FrameShield d a h t δ) :
    (¬FrameShield d w l t δ) ∨ PocketThrough d a l h δ := by
  classical
  by_cases H : FrameShield d w l t δ
  · have Parent := pinned_child_shield_glue hreg U Top ht C M Pr NP Good NoExact Outside
      aw K Pin P S kl lh H
    have L := lh.lt_of_ne fun E => Bad (E ▸ Parent)
    refine .inr ⟨aw.trans S.longer,L,Lev,?_,Parent.stops (L.trans_le ht),Parent.fixed⟩
    intro u z au ul R
    rcases lt_or_ge u w with uw | wu
    · exact (P.closed au uw R).le.trans S.longer.le
    exact S.top.2 (reach_trans ((show Reach w l from S.top.1).lower wu ul) R)
  exact .inl H

#print axioms pinned_child_stops_glue
#print axioms pinned_child_shield_glue
#print axioms pinned_child_bad_or_sealed
end LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedShieldGlue
