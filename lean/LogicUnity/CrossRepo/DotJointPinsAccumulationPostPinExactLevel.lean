import LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinGeometry
import LogicUnity.CrossRepo.DotJointPinsAccumulationThinStops

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinExactLevel

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationCappedSeedDescent DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationCappedNarrow
open DotJointPinsAccumulationCappedAncestry DotJointPinsAccumulationPostPinHistory
open DotJointPinsAccumulationPostPinGeometry DotJointPinsAccumulationCappedPlateauTransfer

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w k h c s : Ω}
include hreg

theorem pinned_child_unique_origin_capped (U : QuietObstruction q d t δ)
    (da : d < a) (ac : a ≤ c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ)
    (NP : ¬IncomingPin d a) (Pa : ReachParent a w) (Pin : PinnedFrom d a w)
    {b : Ω} (P : PinnedFrom d b w) : b = a := by
  rcases lt_trichotomy b a with L | E | L
  · exact (NP ⟨_,P.trim hreg L Pa.reach⟩).elim
  · exact E
  exact (Pa.gap _ L P.lt P.reach).elim

theorem post_pin_cut_flat (U : QuietObstruction q d t δ)
    (da : d < a) (hc : h < c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ)
    (NP : ¬IncomingPin d a) (K : w ⋖ k) (Pin : PinnedFrom d a w)
    (S : SourceGeometry (o) d a w t δ h) (P : CappedPocket d w s c δ)
    (ks : k < s) (sh : s ≤ h) (NS : ¬Step s) : FlatRoof w s := by
  have Ac := Pin.lt.le.trans (S.longer.le.trans hc.le)
  have Pa := narrow_pin_parent hreg U da Ac ct Pr Pin
  intro n x y e X Y i si wi m mi
  have ys := (e.shape.right _ _ si le_rfl).trans_eq Y
  have yt := (ys.le.trans sh).trans S.bound
  have V := Y.trans_lt (sh.trans_lt (S.bound.trans_lt U.base.bound))
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have D := QuietObstruction.exceptional hreg U e V si ((da.le.trans Pin.lt.le).trans wi) yt M
    exact NS ⟨_,Y ▸ U.immediate hreg D.motion⟩
  have R := (show Reach w h from S.top.1).lower wi (ys.le.trans sh)
  have Fix := (post_pin_row_above hreg U da Ac ct Pr NP Pa K Pin
    (fun _ P => pinned_child_unique_origin_capped hreg U da Ac ct Pr NP Pa Pin P)
    S e V si R yt Md (.inr (ks.trans_eq Y.symm))).2
  rcases mi.eq_or_lt with rfl | mm
  · exact X.trans Y.symm
  rcases le_or_gt (x m) w with L | L
  · exact Fix _ mi L
  exact P.fixed e V Y.ge Md mm L.le ((e.shape.left _ _ mm le_rfl).trans_eq X)
    (((e.shape.right _ _ mm le_rfl).trans_eq Y).trans (sh.trans_lt hc))

theorem post_pin_cut_exact_level (U : QuietObstruction q d t δ)
    (da : d < a) (hc : h < c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ)
    (NP : ¬IncomingPin d a) (K : w ⋖ k) (Pin : PinnedFrom d a w)
    (S : SourceGeometry (o) d a w t δ h) (P : CappedPocket d w s c δ)
    (ks : k < s) (sh : s < h) (NS : ¬Step s) (M : AnyMotion (o) d w)
    (H : PostPinHistory (o) d a w w c t δ) :
    ∃ l, SourceGeometry (o) d w s t δ l ∧ l ≤ h ∧
      IsLeast {v | s ≤ v ∧ PrefixLevel w v} l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have G := Shell.of_geometry S
  have Pa := capped_inside_shell_parent hreg G P sh.le
  have Flat := post_pin_cut_flat hreg U da hc ct Pr NP K Pin S P ks sh.le NS
  have Bound (z : Ω) (R : Reach s z) := S.top.2 (reach_trans Pa.reach R)
  obtain ⟨l,T⟩ := bounded_reach_top Bound
  obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder s
  have sl := Uu.lt.trans_le (T.2 ((next_iff Uu).mpr
    (Flat.recurrent_of_limit Pa.lt Pa.reach NS)))
  have lh := Bound _ T.1
  have A := post_pin_cut_plain hreg U da hc ct Pr NP K Pin S P ks sh
  have D : SourceGeometry (o) d w s t δ l :=
    ⟨Pa,NS,A.source,Flat,sl,T,lh.trans S.bound⟩
  have Cδ := ct.trans_lt U.base.bound
  have DC : SourceGeometry (o) d w s t c l := by
    refine ⟨D.parent,D.nonstep,?_,D.flat,D.longer,D.top,D.bound⟩
    intro n x y i e V si Y Yt R Md
    exact D.row e (V.trans Cδ) si Y Yt R Md
  have H' := PostPinHistory.extend hreg H (fun E => (lt_irrefl _ E).elim) P Pa.reach
  have SB := PostPinHistory.source_rows hreg H' Cδ.le
  have NoAge : ∀ v, l < v → ¬Age w s v := fun _ L =>
    thin_skip_parent_child_no_age hreg U (.inr M) DC (lh.trans_lt hc) SB
      (fun _ rv vs => P.level rv.le vs) L
  have R : Reach s l := T.1
  refine ⟨l,D,lh,⟨⟨sl.le,?_⟩,?_⟩⟩
  · obtain ⟨j,J⟩ := exists_covBy_of_noMaxOrder l
    exact (prefix_level_iff (P.low.trans sl) J).mpr fun H =>
      NoAge _ J.lt (E.comp (R.param P.low) H)
  · intro z Z
    change s ≤ z ∧ PrefixLevel w z at Z
    apply le_of_not_gt
    intro zl
    obtain ⟨j,J⟩ := exists_covBy_of_noMaxOrder z
    exact (prefix_level_iff (P.low.trans_le Z.1) J).mp Z.2
      (age_part hreg (R.param P.low) Z.1 J.le (le_of_not_gt (J.2 zl)))

#print axioms post_pin_cut_exact_level
end LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinExactLevel
