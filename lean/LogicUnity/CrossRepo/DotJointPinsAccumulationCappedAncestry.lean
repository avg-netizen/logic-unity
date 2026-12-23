import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedSeedDescent
import LogicUnity.CrossRepo.DotJointPinsAccumulationShellTransition

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedAncestry

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationCappedSeedDescent DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationCappedMax DotJointPinsAccumulationRelativeBoundary

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h w : Ω}
include hreg

/-- Ordinary rows below the visible cap exclude actual pins there,
even if the same root has a distinguished pin at or above that cap. -/
theorem capped_ancestor_no_pin (U : QuietObstruction q d t δ)
    {b v : Ω} (db : d < b) (A : CappedAncestor d b w t δ)
    (vw : v < w) (wt : w ≤ t) : ¬PinnedFrom d b v := by
  classical
  intro P
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have D := pin_shorten_to_successor P.pin.choose_spec K
  have kt := (le_of_not_gt (K.2 vw)).trans wt
  have Md : Marked (Response 1 (cons b (fun _ => k)) (cons v (fun _ => k)) E E) k d d := by
    refine ⟨{d},fun z m => ?_,fun _ _ Q I => (Q.fix _ (I (by simp)) db).ge⟩
    obtain rfl := Finset.mem_singleton.mp m
    exact db.trans (P.lt.trans K.lt)
  have H := A.row D (kt.trans_lt U.base.bound) (i:=0) (by decide) vw (vw.le.trans wt) P.reach Md
  exact P.lt.ne (H.2 0 (by decide) le_rfl)

theorem CappedAncestor.source_rows (A : CappedAncestor d r w t δ) (D : w ≤ δ) :
    SourceRow (o) d r t w := by
  intro n x y i e V si ry yt R Md
  obtain ⟨M,F⟩ := A.row e (V.trans_le D) si ((e.shape.right _ _ si le_rfl).trans V) yt R Md
  exact .inl ⟨⟨M,fun _ H => (A.no_incoming ⟨_,H⟩).elim⟩,F⟩

theorem CappedPrior.on_cap (P : CappedPrior d r w t δ) (D : w ≤ δ) :
    SourceRowsBefore (o) d r t w := by
  intro b br M R
  exact CappedAncestor.source_rows hreg (P _ M.choose_spec.1 br R) D

theorem PlainAnchor.to_capped (A : PlainAnchor d r t δ) : CappedAncestor d r w t δ :=
  ⟨fun {_ _ _ _} e V si _ yt R Md => A.row e V si (reach_le R) yt R Md,A.no_incoming⟩

theorem CappedPrior.next (Pr : CappedPrior d r w t δ) (A : CappedAncestor d r w t δ)
    (P : CappedPocket d r s w δ) (R : Reach r s) :
    CappedPrior d s w t δ := by
  intro b db bs B
  rcases lt_trichotomy b r with br | E | rb
  · exact Pr _ db br (B.lower br.le P.low.le)
  · exact E.symm ▸ A
  exact (lt_irrefl s (P.closed rb bs B)).elim

theorem capped_inside_shell_parent (G : Shell r h t) (P : CappedPocket d r s w δ) (sh : s ≤ h) :
    ReachParent r s :=
  ⟨P.low,(show Reach r h from G.top.1).lower P.low.le sh,fun _ ru us R => (lt_irrefl s) (P.closed ru us R)⟩

/-- The next proper child of a bounded capped frame is completely
ordinary even in the ambient system, because all of its reached inputs
are confined below the visible cap. -/
theorem capped_inside_shell_child (U : QuietObstruction q d t δ)
    (dr : d < r) (G : Shell r h t) (hw : h < w) (wt : w ≤ t)
    (A : CappedAncestor d r w t δ) (P : CappedPocket d r s w δ) (sh : s < h) :
    PlainAnchor d s t δ := by
  have Ps := capped_inside_shell_parent hreg G P sh.le
  have No : ¬IncomingPin d s := by
    rintro ⟨b,T⟩
    rcases lt_trichotomy b r with br | E | rb
    · exact A.no_incoming ⟨_,T.trim hreg br Ps.reach⟩
    · exact capped_ancestor_no_pin hreg U dr A (sh.trans hw) wt (E ▸ T)
    exact (lt_irrefl s) (P.closed rb T.lt T.reach)
  refine ⟨?_,No⟩
  intro n x y i e V si sy yt R Md
  have Rr := reach_trans Ps.reach R
  have yw := (G.top.2 Rr).trans_lt hw
  obtain ⟨Mr,Fixr⟩ := A.row e V si yw yt Rr Md
  have Roof := sy.trans_lt (e.shape.right _ _ si le_rfl)
  have Xi : s ≤ x i := le_of_not_gt fun X => by
    have E : x i = y i := by
      rcases le_or_gt (x i) r with L | L
      · exact Fixr _ si.le L
      exact P.fixed e V Roof.le Md si L.le X yw
    exact X.not_ge (sy.trans_eq E.symm)
  have Ms := Ps.mark e si Xi R Mr
  refine ⟨Ms,fun m mi xm => ?_⟩
  rcases xm.eq_or_lt with E | X
  · exact marked_finite e Ms mi (E.symm ▸ FiniteLayer.base _)
  have mI : m < i := lt_of_not_ge fun I => by
    have Xle : x i ≤ x m := I.eq_or_lt.elim (fun E => (congrArg x E).le)
      (fun L => (e.shape.left _ _ L mi).le)
    exact X.not_ge (Xi.trans Xle)
  have yw' := (e.shape.right _ _ mI si.le).trans yw
  rcases le_or_gt (x m) r with L | L
  · exact Fixr _ mi L
  exact P.fixed e V Roof.le Md (mI.trans si) L.le X yw'

theorem capped_inside_shell_flat (U : QuietObstruction q d t δ)
    (dr : d < r) (G : Shell r h t) (hw : h < w)
    (A : CappedAncestor d r w t δ) (P : CappedPocket d r s w δ)
    (sh : s ≤ h) (N : ¬Step s) : FlatRoof r s := by
  intro n x y e X Y i si ry m mi
  have ys := (e.shape.right _ _ si le_rfl).trans_eq Y
  have yt := (ys.le.trans sh).trans G.bound
  have V := Y.trans_lt (sh.trans_lt (G.bound.trans_lt U.base.bound))
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have D := QuietObstruction.exceptional hreg U e V si (dr.le.trans ry) yt M
    exact N ⟨_,Y ▸ U.immediate hreg D.motion⟩
  have Fix := (A.row e V si (ys.trans (sh.trans_lt hw)) yt
    ((show Reach r h from G.top.1).lower ry (ys.le.trans sh)) Md).2
  rcases mi.eq_or_lt with rfl | mm
  · exact X.trans Y.symm
  rcases le_or_gt (x m) r with xr | xr
  · exact Fix _ mi xr
  exact P.fixed e V Y.ge Md mm xr.le ((e.shape.left _ _ mm le_rfl).trans_eq X)
    (((e.shape.right _ _ mm le_rfl).trans_eq Y).trans (sh.trans_lt hw))

theorem capped_inside_shell_geometry (U : QuietObstruction q d t δ)
    (dr : d < r) (G : Shell r h t) (hw : h < w) (wt : w ≤ t)
    (A : CappedAncestor d r w t δ) (P : CappedPocket d r s w δ)
    (sh : s < h) (N : ¬Step s) :
    ∃ l, SourceGeometry (o) d r s t δ l ∧ l ≤ h := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Ps := capped_inside_shell_parent hreg G P sh.le
  have Flat := capped_inside_shell_flat hreg U dr G hw A P sh.le N
  have H (z) (R : Reach s z) := G.top.2 (reach_trans Ps.reach R)
  obtain ⟨l,T⟩ := bounded_reach_top H
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  have kl := T.2 ((next_iff K).mpr (Flat.recurrent_of_limit Ps.lt Ps.reach N))
  have lh := H _ T.1
  exact ⟨l,⟨Ps,N,(capped_inside_shell_child hreg U dr G hw wt A P sh).source,
    Flat,K.lt.trans_le kl,T,lh.trans G.bound⟩,lh⟩

theorem capped_inside_shell_exact_level (U : QuietObstruction q d t δ)
    (dr : d < r) (G : Shell r h t) (hw : h < w) (wt : w ≤ t)
    (A : CappedAncestor d r w t δ) (Pr : CappedPrior d r w t δ)
    (P : CappedPocket d r s w δ) (sh : s < h) (N : ¬Step s) (M : AnyMotion (o) d r) :
    ∃ l, SourceGeometry (o) d r s t δ l ∧ l ≤ h ∧
      IsLeast {v | s ≤ v ∧ PrefixLevel r v} l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l,S,lh⟩ := capped_inside_shell_geometry hreg U dr G hw wt A P sh N
  have Wδ := wt.trans U.base.bound.le
  have SW : SourceGeometry (o) d r s t w l := by
    refine ⟨S.parent,S.nonstep,?_,S.flat,S.longer,S.top,S.bound⟩
    intro n x y i e V si sx yt R Md
    exact S.row e (V.trans_le Wδ) si sx yt R Md
  have SB := CappedPrior.on_cap hreg (CappedPrior.next hreg Pr A P S.parent.reach) Wδ
  have NoAge : ∀ v, l < v → ¬Age r s v := fun _ lv =>
    thin_skip_parent_child_no_age hreg U (.inr M) SW (lh.trans_lt hw) SB
      (fun _ rv vs => P.level rv.le vs) lv
  have R : Reach s l := S.top.1
  refine ⟨l,S,lh,⟨⟨S.longer.le,?_⟩,?_⟩⟩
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

#print axioms capped_ancestor_no_pin
#print axioms capped_inside_shell_exact_level
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedAncestry
