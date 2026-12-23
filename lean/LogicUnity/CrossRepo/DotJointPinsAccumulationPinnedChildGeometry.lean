import LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedChild
import LogicUnity.CrossRepo.DotJointPinsAccumulationThinStops

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedChildGeometry

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationPlateauExactRoof DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationPinnedChild

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w h k : Ω}

theorem pinned_child_geometry (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t) (wt : w ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (aw : a < w) (K : w ⋖ k)
    (Pin : DirectPin a w k) (P : CappedPocket d a w w δ) (NS : ¬Step w) :
    ∃ l, SourceGeometry (o) d a w t δ l ∧ l ≤ h ∧ PrefixLevel a l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have da := M.choose_spec.1
  have at' := (reach_le Top.1).trans ht
  have Pa := plateau_pin_parent hreg U da at' Pr
    (show PinnedFrom d a w from ⟨da,aw,k,Pin⟩)
  have B := plateau_row_inside_cap hreg U Top ht C M Pr NP Good aw K Pin
  have Flat := capped_cut_flat hreg U da wt Pa B P NS
  have Row := pinned_child_source_row hreg U Top ht wt C M Pr NP Good NoExact aw K Pin P
  have Bound (z : Ω) (R : Reach w z) := Top.2 (reach_trans Pa.reach R)
  obtain ⟨l,T⟩ := bounded_reach_top Bound
  have lh := Bound _ T.1
  have wl := K.lt.trans_le (T.2 ((next_iff K).mpr (Flat.recurrent_of_limit aw Pa.reach NS)))
  have D : SourceGeometry (o) d a w t δ l := ⟨Pa,NS,Row,Flat,wl,T,lh.trans ht⟩
  have Early := plateau_source_row_with_pin hreg U Top ht C M Pr NP Good aw K Pin
  have SB : SourceRowsBefore (o) d w t δ := by
    intro b bw Mb R
    rcases lt_trichotomy b a with ba | E | ab
    · exact (Pr _ Mb.choose_spec.1 ba (R.lower ba.le aw.le)).source
    · exact E.symm ▸ Early
    exact (Pa.gap _ ab bw R).elim
  have NoAge : ∀ v, l < v → ¬Age a w v := fun _ L =>
    thin_skip_parent_child_no_age hreg U (.inr M) D (lh.trans_lt (ht.trans_lt U.base.bound))
      SB (fun _ av vw => P.level av.le vw) L
  obtain ⟨j,J⟩ := exists_covBy_of_noMaxOrder l
  have Lev := (prefix_level_iff (aw.trans wl) J).mpr fun H =>
    NoAge _ J.lt (E.comp ((show Reach w l from T.1).param aw) H)
  exact ⟨l,D,lh,Lev⟩

#print axioms pinned_child_geometry
end LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedChildGeometry
