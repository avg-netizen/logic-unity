import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedCross
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedDefect

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPlainFrameGeometry
open DotJointPinsAccumulationFrameRestore DotJointPinsAccumulationNestedGlue
open DotJointPinsAccumulationGlue DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationHorizon DotJointPinsAccumulationFrameShield
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationCappedMax
open DotJointPinsAccumulationCappedCross DotJointPinsAccumulationPlateauDoubleMark

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l w : Ω}

def CappedHorizonFixed (d r l w δ : Ω) : Prop :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → l < y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → r ≤ x i → x i ≤ l → y i < w → x i = y i

structure CappedShield (d r l w t δ : Ω) : Prop where
  fixed : CappedHorizonFixed d r l w δ
  stops : l < t → FrameStops d r l

theorem capped_stops_glue (U : QuietObstruction q d t δ) (dr : d < r)
    (P : CappedPocket d r s w δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Mr : AnyMotion (o) d r)
    (Stop : FrameStops d s l) (lt : l < t) : FrameStops d r l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v j k rv vl lj jk
  rcases lt_or_ge v s with vs | sv
  · exact P.stop rv vs (S.longer.le.trans lj.le) (.inl jk)
  obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder l
  have ut := le_of_not_gt (K.2 lt)
  have uk := (le_of_not_gt (K.2 lj)).trans_lt jk
  obtain ⟨A,AL,AT⟩ := no_lift_plain_from_seed hreg U (dr.trans P.low) S PS P.low.le Mr K.lt ut uk
  obtain ⟨B,BL,BT⟩ := Stop sv vl lj jk
  refine ⟨A ∪ B, fun z m => (Finset.mem_union.mp m).elim (AL z) (BL z), ?_⟩
  intro F b f I Q R
  by_contra! rf
  have sf := le_of_not_gt fun fs => sv.not_gt (P.closed rf fs R)
  exact AT (Finset.subset_union_left.trans I) Q
    (le_antisymm (BT (Finset.subset_union_right.trans I) Q R) sf)


theorem capped_child_shield_glue (U : QuietObstruction q d t δ) (dr : d < r)
    (P : CappedPocket d r s w δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Mr : AnyMotion (o) d r)
    (Shield : CappedShield d s l w t δ) : CappedShield d r l w t δ := by
  refine ⟨?_, fun lt => capped_stops_glue hreg U dr P S PS Mr (Shield.stops lt) lt⟩
  intro n i x y e V ly Md si rx xl yw
  rcases lt_or_ge (x i) s with xs | sx
  · exact P.fixed e V (S.longer.le.trans ly.le) Md si rx xs yw
  exact Shield.fixed e V ly Md si sx xl yw

/-- The missing stop cannot remain at the large terminal horizon.
After localizing the tests to the unpinned side it forces an ordinary
nonstep child with a genuine, strictly smaller capped-shield defect. -/
theorem no_cover_forces_smaller_capped_defect (U : QuietObstruction q d t δ)
    (dr : d < r) (wt : w ≤ t) (Pr : PlainPrior d r t δ)
    (NP : ¬IncomingPin d r) (Pin : PinnedFrom d r w)
    (B : RowBelowCap d r w t δ) (M : AnyMotion (o) d r)
    (Moves : ∀ z < r, ∃ s, z < s ∧ s < r ∧ AnyMotion (o) d s)
    (NoCover : ¬CappedPocket d r w w δ) :
    ∃ s l, r < s ∧ s < l ∧ l < w ∧ PlainAnchor d s t δ ∧
      SourceGeometry (o) d r s t δ l ∧ PrefixLevel r l ∧
      CappedPocket d r s w δ ∧ ¬CappedShield d s l w t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rt := Pin.lt.le.trans wt
  have Pa := plateau_pin_parent hreg U dr rt Pr Pin
  obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨s,P,Max⟩ := CappedPocket.exists_max ⟨u,capped_seed hreg Pa wt B K⟩
  have sw := P.bound.lt_of_ne fun E => NoCover (E ▸ P)
  have NoExact (k : Ω) (rk : r < k) : NoLift d r k := by
    obtain ⟨r₀,D,S,M₀⟩ := Moves d dr
    obtain ⟨r₁,L,T,M₁⟩ := Moves r₀ S
    exact no_exact_plateau_lift_of_two_movers hreg U L T rk rt Pr M₀ M₁
  have NS := capped_max_nonstep hreg U dr wt Pr B Pin.reach P sw M NoExact Max
  obtain ⟨l,S,lw,L⟩ := capped_cut_exact_level hreg U dr wt Pr NP Pin B P sw NS M
  have A := capped_cut_plain hreg U dr rt Pr NP Pin B P sw
  refine ⟨s,l,P.low,S.longer,lw,A,S,L.1.2,P,?_⟩
  intro H
  have G := capped_child_shield_glue hreg U dr P S A.row M H
  have W : CappedThrough d r l w δ := by
    refine ⟨P.low.trans S.longer,lw,L.1.2,?_,G.stops (lw.trans_le wt),G.fixed⟩
    intro b z rb bl R
    rcases lt_or_ge b s with bs | sb
    · exact (P.closed rb bs R).le.trans S.longer.le
    exact S.top.2 (reach_trans ((show Reach s l from S.top.1).lower sb bl) R)
  obtain ⟨j',J'⟩ := exists_covBy_of_noMaxOrder l
  exact (S.longer.trans J'.lt).not_ge (Max _ (CappedPocket.of_through W J'))

#print axioms no_cover_forces_smaller_capped_defect
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedDefect
