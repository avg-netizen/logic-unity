import LogicUnity.CrossRepo.DotJointPinsAccumulationPlainFrame

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlainFrameGeometry
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationRelativeBoundary
open DotJointPinsReachLimitGeometryWindow DotJointPinsAccumulationPocketBelow
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h a b k : Ω}


theorem frame_parent (P : PocketBelow d r s h δ)
    (G : SourceGeometry (o) d b r t δ h) : ReachParent r s :=
  ⟨P.low,(show Reach r h from G.top.1).lower P.low.le P.bound,
    fun _ ru us R => (lt_irrefl s) (P.closed ru us R)⟩

theorem frame_cut_row (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ)
    (G : SourceGeometry (o) d b r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) : SourceRow (o) d s t δ := by
  intro n x y i e V si sy yt R Md
  have Rr := reach_trans (frame_parent hreg P G).reach R
  have yh := G.top.2 Rr
  obtain ⟨Mr, Fixr⟩ := Anchor.row e V si
    (P.low.le.trans sy) yt Rr Md
  have roof := sy.trans_lt (e.shape.right _ _ si le_rfl)
  have Low : ∀ m < n, x m < s → x m = y m := by
    intro m mi xs
    rcases le_or_gt (x m) r with xr | rx
    · exact Fixr _ mi.le xr
    exact P.fixed e V roof.le Md mi rx.le xs
  have sx := le_of_not_gt fun X => X.not_ge (sy.trans_eq (Low _ si X).symm)
  have Ms := (frame_parent hreg P G).mark e si sx R Mr
  refine .inl ⟨⟨Ms, fun _ B => (frame_cut_no_incoming hreg U dr Anchor P G.bound (frame_parent hreg P G).reach sh ⟨_,B⟩).elim⟩,?_⟩
  intro m mi xs
  rcases xs.eq_or_lt with E | X
  · exact marked_finite e Ms mi (E.symm ▸ FiniteLayer.base _)
  rcases mi.eq_or_lt with E | M
  · exact (X.not_ge (E ▸ sx.trans (e.shape.left _ _ si le_rfl).le)).elim
  exact Low _ M X

theorem frame_cut_flat (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ)
    (G : SourceGeometry (o) d b r t δ h)
    (P : PocketBelow d r s h δ) (N : ¬Step s) : FlatRoof r s := by
  intro n x y e X Y i si ry m mi
  have yt := ((e.shape.right _ _ si le_rfl).trans_eq Y).le.trans (P.bound.trans G.bound)
  have V := Y.trans_lt (P.bound.trans_lt (G.bound.trans_lt U.base.bound))
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have D := QuietObstruction.exceptional hreg U e V si (dr.le.trans ry) yt M
    exact N ⟨_, Y ▸ U.immediate hreg D.motion⟩
  have R := (show Reach r h from G.top.1).lower ry
    (((e.shape.right _ _ si le_rfl).trans_eq Y).le.trans P.bound)
  obtain ⟨_, Fix⟩ := Anchor.row e V si ry yt R Md
  rcases mi.eq_or_lt with rfl | m'
  · exact X.trans Y.symm
  rcases le_or_gt (x m) r with xr | xr
  · exact Fix _ mi xr
  exact P.fixed e V Y.ge Md m' xr.le ((e.shape.left _ _ m' le_rfl).trans_eq X)

theorem frame_cut_geometry (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ)
    (G : SourceGeometry (o) d b r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) (N : ¬Step s) :
    ∃ l, SourceGeometry (o) d r s t δ l ∧ l ≤ h := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have A := frame_parent hreg P G
  have B := frame_cut_flat hreg U dr Anchor G P N
  have H (z) (R : Reach s z) := G.top.2 (reach_trans A.reach R)
  obtain ⟨l, T⟩ := bounded_reach_top H
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder s
  have kl := T.2 ((next_iff K).mpr (B.recurrent_of_limit A.lt A.reach N))
  have lh := H _ T.1
  exact ⟨l, ⟨A, N, frame_cut_row hreg U dr Anchor G P sh, B, K.lt.trans_le kl, T, lh.trans G.bound⟩, lh⟩

theorem frame_cut_exact_level (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    (G : SourceGeometry (o) d b r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) (N : ¬Step s)
    (Mr : AnyMotion (o) d r) :
    ∃ l, SourceGeometry (o) d r s t δ l ∧ l ≤ h ∧
      IsLeast {v | s ≤ v ∧ PrefixLevel r v} l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l, S, lh⟩ := frame_cut_geometry hreg U dr Anchor G P sh N
  have NoAge : ∀ v, l < v → ¬Age r s v := fun _ lv =>
    thin_skip_parent_child_no_age hreg U (.inr Mr) S (lh.trans_lt (G.bound.trans_lt U.base.bound))
      ((Pr.extend P (frame_parent hreg P G).reach Anchor).source_rows (hreg := hreg)) (fun _ rv vs => P.level rv.le vs) lv
  have R : Reach s l := S.top.1
  refine ⟨l, S, lh, ⟨⟨S.longer.le, ?_⟩, ?_⟩⟩
  · obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
    exact (prefix_level_iff (P.low.trans S.longer) K).mpr fun H =>
      NoAge _ K.lt (E.comp (R.param P.low) H)
  · intro v V
    change s ≤ v ∧ PrefixLevel r v at V
    apply le_of_not_gt
    intro vl
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
    exact (prefix_level_iff (P.low.trans_le V.1) K).mp V.2
      (age_part hreg (R.param P.low) V.1 K.le (le_of_not_gt (K.2 vl)))


theorem frame_cut_plain (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ)
    (G : SourceGeometry (o) d b r t δ h) (P : PocketBelow d r s h δ)
    (sh : s < h) : PlainAnchor d s t δ := by
  have N := frame_cut_no_incoming hreg U dr Anchor P G.bound (frame_parent hreg P G).reach sh
  exact ⟨(frame_cut_row hreg U dr Anchor G P sh).plain hreg N (relative_cut_not_cofinal P), N⟩

#print axioms frame_cut_row
#print axioms frame_cut_exact_level
#print axioms frame_cut_plain
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlainFrameGeometry
