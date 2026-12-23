import LogicUnity.CrossRepo.DotJointPinsAccumulationInnerStops

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationInnerAtHorizon

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitCoreReduction
open DotJointPinsAccumulationInner DotJointPinsAccumulationInnerMin
open DotJointPinsAccumulationInnerStops DotJointPinsAccumulationGlue

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h a w k v j l : Ω}

theorem inner_seal_of_interior (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) (Ra : r < a) (ah : a ≤ h)
    (M : AnyMotion (o) d a) (I : InteriorE d a t δ) (Rows : RowsFrom (o) d r a t δ) :
    ∃ w k c, InnerSeal d r a w k c t ∧ c ≤ h := by
  obtain ⟨n, x, y, i, w, k, e, s, R, Y, V, AW, WY, K, KY, P, Ka, Md, Marks, Wm, First⟩ := I.witness
  obtain ⟨H, Pin, Ra', T⟩ := thin_skip_interior_roof_exact hreg U M I.reachLimit I.origins
    (PB.rows_before Rows Ra.le le_rfl) e V s R Y AW WY K KY P Ka Md Marks Wm First
  have B := inner_long_pin_block hreg U M Ra Rows Pin Ra' AW K.lt H.lt T
  have top := G.top.2 (reach_trans ((show Reach r h from G.top.1).lower Ra.le ah) Ra')
  exact ⟨w, k, y n, ⟨M.choose_spec.1, Ra, AW, K, H, P, Pin, Ra', T, B⟩, top⟩

/-- At the actual horizon, a base image equal to r cannot escape: r is
active and the image of the next test point would have to exceed h. -/
theorem horizon_active_stop (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (Mr : AnyMotion (o) d r) (M : AnyMotion (o) d a)
    (D : InnerSeal d r a w k h t) (Rows : RowsFrom (o) d r a t δ)
    (Act : ChainActive (o) d v) (vh : v ≤ h) (hj : h < j) (jt : j ≤ t) (jl : j < l) :
    ChainStop d d v l := by
  classical
  rcases lt_or_ge v r with vr | rv
  · exact PB.stop Act.low vr (G.longer.le.trans hj.le) (.inl jl)
  obtain ⟨A, AL, AT⟩ := inner_pin_roof_test hreg U PB.low.le D.bound (D.interval hreg U M)
    (first_inner_roof_min hreg U PB.low.le D.after D.reach D.bound Rows)
  refine ⟨{d,r,h,j} ∪ A, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m
    exacts [PB.low.trans (G.longer.trans (hj.trans jl)), G.longer.trans (hj.trans jl),
      hj.trans jl, jl, (AL _ m).trans_lt (hj.trans jl)]
  intro F s f I Q R
  by_contra! df
  have rf := PB.source_above rv df R
  have fr := rf.trans (Q.mono _ (I (by simp)) _ (I (by simp)) PB.low).le
  have Z := AT (Finset.subset_union_right.trans I) Q (Act.before hreg R df.le) fr
  have Hj := Z.trans_lt (Q.mono _ (I (by simp)) _ (I (by simp)) hj)
  have DC := (U.limit.reach hreg U.lt.le).2.lower (PB.low.le.trans (G.longer.le.trans hj.le)) jt
  have FR : Reach (f d) (f j) := Q.keep _ _ _ DC (fun _ _ => ⟨I (by simp), I (by simp)⟩)
  rcases rf.eq_or_lt with E | E
  · exact Hj.not_ge (G.top.2 (E.symm ▸ FR))
  exact Hj.not_ge (D.cap PB.low.le E ((reach_le R).trans vh) FR)

theorem inner_hits_horizon_stops (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (PB : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) (ht : h < t)
    (Mr : AnyMotion (o) d r) (M : AnyMotion (o) d a)
    (D : InnerSeal d r a w k h t) (Rows : RowsFrom (o) d r a t δ) :
    HorizonStops d r h := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v j l rv vh hj jl
  obtain ⟨s, K⟩ := exists_covBy_of_noMaxOrder h
  have st := le_of_not_gt (K.2 ht)
  have sl := (le_of_not_gt (K.2 hj)).trans_lt jl
  have ds := PB.low.trans (G.longer.trans K.lt)
  have R := (U.limit.reach hreg U.lt.le).2.lower ds.le st
  have Parent : ReachParent d s := by
    refine ⟨ds, R, ?_⟩
    intro u du us Q
    by_cases ur : u < r
    · exact (PB.closed du ur Q).not_ge (G.longer.trans K.lt).le
    have ru := le_of_not_gt ur
    have Ru := (show Reach r h from G.top.1).lower ru (K.le_of_lt us)
    exact K.lt.not_ge (G.top.2 (reach_trans Ru Q))
  apply stop_from_first_inactive hreg U Parent (.inl rfl) (PB.low.trans_le rv)
    (vh.trans_lt K.lt) st sl.le (.inl sl)
  · exact fun _ _ zv A => horizon_active_stop hreg U PB G Mr M D Rows A (zv.trans vh) K.lt st sl
  intro b db S' Rb Nb u _ La H
  have rb : r ≤ b := PB.source_above rv db Rb
  have rb' := rb.lt_of_ne (fun E => Nb (E ▸ Mr))
  have bh := ((reach_le Rb).trans vh).lt_of_ne (fun e => S' ⟨_, e.symm ▸ D.second⟩)
  have bk := (D.second.le_of_lt bh).lt_of_ne (fun e => S' ⟨_, e.symm ▸ D.first⟩)
  have bw := D.first.le_of_lt bk
  obtain ⟨z, Z⟩ := (D.immediate hreg U Rows).geometry hreg U PB J D.bound b rb'.le bh S' _ La H
  have zw : z < w := by
    by_contra! wz
    have B := (show Reach b z from Z.top.1).lower bw wz
    exact Nb ((ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt)) B db.le).resolve_left db.ne')
  exact ⟨z, Z.top, local_source_relative hreg U Z (zw.trans (D.first.lt.trans D.second.lt)) La.low Nb⟩

#print axioms inner_seal_of_interior
#print axioms horizon_active_stop
#print axioms inner_hits_horizon_stops
end LogicUnity.CrossRepo.DotJointPinsAccumulationInnerAtHorizon
