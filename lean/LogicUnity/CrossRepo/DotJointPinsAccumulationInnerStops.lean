import LogicUnity.CrossRepo.DotJointPinsAccumulationGlue

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationInnerStops
open JointPinsClosure DotJointPinsAccumulationInner DotJointPinsAccumulationInnerMin

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c c₀ d p q t : Ω} {n : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r r₀ δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}
variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)
variable {α β χ : Ω}
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
  DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanLower DotJointPinsReachLimitPlanPinnedFix
  DotJointPinsReachLimitRowsOnlyRepair DotJointPinsReachLimitRowsOnlyLeastCase
  DotJointPinsReachLimitAncestralRestore DotJointPinsReachLimitMovingWindow
  DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginOrder
  DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitRestoreOrigin
  DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitHighLanding DotJointPinsReachLimitInputGraphCover
  DotJointPinsReachLimitLandingPrefixRepair DotJointPinsReachLimitOutputHorizon
  DotJointPinsReachLimitCapParameter DotJointPinsReachLimitExactLandingAlternative
  DotJointPinsReachLimitHighParentCopy DotJointPinsReachLimitGeometryOriginCap
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitPivot
  DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitStopFrontier
  DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitLocalOriginCap
  DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitRowsOnlyWeakRepair
open DotJointPinsReachLimitNormalizeStop
open DotJointPinsReachLimitIntegratedEFrontier DotJointPinsReachLimitGeometryInterior
  DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitPathTrap
  DotJointPinsReachLimitCofinalRankFrontier
open JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
open DotJointPinsReachLimitRowsOnlyInteriorTop DotJointPinsReachLimitSingleOrigin
  DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitMark
  DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction
  DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail
variable {κ : Ω}
open DotJointPinsReachLimitLeastCase DotJointPinsReachLimitPacketKeep
  DotJointPinsReachLimitRowsOnlyPacketKeep DotJointPinsReachLimitRowsOnlyEscape
  DotJointPinsReachLimitRowsOnlyPlanLower DotJointPinsReachLimitRowsOnlyPlanBuild
  DotJointPinsReachLimitAllOriginFloor
open JointPinsClosureClusterSite
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitWeakBandLower
  DotJointPinsReachLimitWeakBandRepair
variable {a₀ : Ω}
open DotJointPinsReachLimitCofinalDirect DotJointPinsReachLimitOutgoingHorizon
  DotJointPinsReachLimitGeneralRepair DotJointPinsReachLimitRows
open DotJointPinsReachLimitOriginStopGeometry DotJointPinsReachLimitCapObstruction
  DotJointPinsReachLimitGeometryStopFrontier DotJointPinsReachLimitHeight
  DotJointPinsReachLimitParentHorizonTest DotJointPinsReachLimitLocalFixedStamp
  DotJointPinsReachLimitHighTopRespond DotJointPinsReachLimitRemoteHorizonCore


variable {h : Ω}

structure InnerSeal (d r a w k c t : Ω) : Prop where
  low : d < a
  after : r < a
  pinLt : a < w
  first : w ⋖ k
  second : k ⋖ c
  pin : DirectPin a w k
  longPin : DirectPin a w c
  reach : Reach a c
  bound : c ≤ t
  test : BlockThrough d r a c

theorem InnerSeal.cap (D : InnerSeal d r₀ a w k c t) (dr : d ≤ r₀)
    (ru : r₀ < u) (uc : u ≤ c) (R : Reach u j) : j ≤ c :=
  inner_cap D.test dr D.after D.reach ru uc R

theorem InnerSeal.interval (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (D : InnerSeal d r₀ a w k c t) : PinIntervalAbove d r₀ c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, H⟩ := exists_covBy_of_noMaxOrder a
  have pc := le_of_not_gt (H.2 (D.pinLt.trans (D.first.lt.trans D.second.lt)))
  exact ⟨a, p, w, k, D.after, pc, QuietObstruction.direct hreg U (M.choose_spec.trim H) (pc.trans D.bound),
    D.pinLt, D.first.lt, D.second.lt, D.longPin, D.reach⟩
theorem InnerSeal.immediate (U : QuietObstruction q d t δ)
    (D : InnerSeal d r₀ a w k c t) (Rows : RowsFrom (o) d r₀ a t δ) : ThinImmediateBetween (o) d r₀ c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro p v l Rp A R N L
  refine ⟨N.hi, ?_⟩
  intro z vz zl
  obtain ⟨j, K⟩ := exists_covBy_of_noMaxOrder p
  have jv := le_of_not_gt (K.2 N.1)
  have dp := A.choose_spec.1
  have pv := N.1
  have vc := N.hi.trans L
  have pc := pv.trans vc
  have od := (botElem_le hreg _).trans_lt U.limit.1
  let G : Finset Ω := {o, d, r₀, p, j, v, z, l, w}
  have oG : o ∈ G := by simp [G]
  have dG : d ∈ G := by simp [G]
  have r0G : r₀ ∈ G := by simp [G]
  have pG : p ∈ G := by simp [G]
  have vG : v ∈ G := by simp [G]
  have zG : z ∈ G := by simp [G]
  have lG : l ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  obtain ⟨f, T⟩ := E.respond D.longPin G (by
    intro x h
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [od.trans (dp.trans pc), dp.trans pc, Rp.trans_lt pc, pc, jv.trans_lt vc, vc,
      zl.trans L, L, D.first.lt.trans D.second.lt])
  have P : PosCopy c a G f := ⟨T.mono, T.fix, T.bound, T.keep⟩
  have fo := P.fix _ oG (od.trans D.low)
  have fd := P.fix _ dG D.low
  have fr0 := P.fix _ r0G D.after
  have fw : f w = a := T.pin 0 (by decide) wG
  have pw := pv.trans_le (D.first.le_of_lt (vz.trans_le (D.second.le_of_lt (zl.trans L))))
  have pa := (P.mono _ pG _ wG pw).trans_eq fw
  have rfp : r₀ ≤ f p := fr0.symm.le.trans (Rp.eq_or_lt.elim (fun e => (congrArg f e).le)
    (fun e => (P.mono _ r0G _ pG e).le))
  have M' := (A.choose_spec.trim K).map P oG dG pG (by simp [G])
  rw [fo, fd] at M'
  have Y := N.map P oG pG vG lG
  rw [fo] at Y
  have Z : Reach (f p) (f v) := P.keep _ _ _ R (fun _ _ => ⟨pG, vG⟩)
  have H : ¬f v ⋖ f l := fun h => h.2 (P.mono _ vG _ zG vz) (P.mono _ zG _ lG zl)
  have B := (P.bound _ lG).le.trans D.bound
  have V := B.trans_lt U.base.bound
  have I := Y.hi.le.trans B
  have Mark : Marked (Response 2 (triple (o) (f p) (f l)) (triple (o) (f v) (f l)) E E)
      (f l) d d := by
    by_contra m
    exact H (U.immediate hreg (QuietObstruction.exceptional hreg U Y.2 V (i := 1)
      (by decide) (M'.1.trans Y.1).le I m).motion)
  rcases Rows _ rfp pa (no_step_of_reach Z Y.1) ⟨_, M'⟩ Y.2 V (i := 1) (by decide) Y.1.le I Z Mark with Q | Q
  · exact Y.1.ne (Q.2 1 (by decide) le_rfl)
  exact H Q.step


/-- Relative stops hold for all active inputs in a genuine inner pocket. -/
theorem InnerSeal.active_stop (U : QuietObstruction q d t δ)
    (G : SourceGeometry (o) d d r₀ t δ h) (M : AnyMotion (o) d a)
    (D : InnerSeal d r₀ a w k c t) (Rows : RowsFrom (o) d r₀ a t δ)
    (Act : ChainActive (o) d v) (vc : v ≤ c) (cj : c < j) (jt : j ≤ t) (jl : j < l) :
    ChainStop d r₀ v l := by
  classical
  have ac := reach_le D.reach
  have dc := D.low.le.trans ac
  have dr := G.parent.lt.le
  have rc := D.after.le.trans ac
  obtain ⟨A, AL, AT⟩ := inner_pin_roof_test hreg U dr D.bound (D.interval hreg U M)
    (first_inner_roof_min hreg U dr D.after D.reach D.bound Rows)
  refine ⟨{d,r₀,c,j} ∪ A, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m
    exacts [dc.trans_lt (cj.trans jl), rc.trans_lt (cj.trans jl),
      cj.trans jl, jl, (AL _ m).trans_lt (cj.trans jl)]
  intro F s f I Q R
  by_contra! rd
  have df := G.parent.lt.trans rd
  have fr := rd.trans (Q.mono _ (I (by simp)) _ (I (by simp)) G.parent.lt)
  have Z := AT (Finset.subset_union_right.trans I) Q (Act.before hreg R df.le) fr.le
  have DC := (U.limit.reach hreg U.lt.le).2.lower (dc.trans cj.le) jt
  have FR : Reach (f d) (f j) := Q.keep _ _ _ DC (fun _ _ => ⟨I (by simp), I (by simp)⟩)
  exact (Z.trans_lt (Q.mono _ (I (by simp)) _ (I (by simp)) cj)).not_ge
    (D.cap dr rd ((reach_le R).trans vc) FR)

/-- If there is room after the pocket in the original component, the next
point has reach-parent r. -/
theorem InnerSeal.next_parent (G : SourceGeometry (o) d d r₀ t δ h)
    (D : InnerSeal d r₀ a w k c t) (K : c ⋖ j) (jh : j ≤ h) : ReachParent r₀ j :=
  ⟨D.after.trans_le ((reach_le D.reach).trans K.le),
    (show Reach r₀ h from G.top.1).lower (D.after.le.trans ((reach_le D.reach).trans K.le)) jh,
    fun _ ru uj R => K.lt.not_ge (D.cap G.parent.lt.le ru (K.le_of_lt uj) R)⟩

/-- Relative stops extend from active inputs to every input of the pocket.
This stops at r, not at the original base d. -/
theorem InnerSeal.stop_all (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (PB : ThinProtectedBelow (o) d r₀ t δ)
    (G : SourceGeometry (o) d d r₀ t δ h) (Mr : AnyMotion (o) d r₀)
    (M : AnyMotion (o) d a) (D : InnerSeal d r₀ a w k c t)
    (Rows : RowsFrom (o) d r₀ a t δ) (rv : r₀ ≤ v) (vc : v ≤ c)
    (K : c ⋖ j) (jh : j ≤ h) (jl : j < l) : ChainStop d r₀ v l := by
  rcases rv.eq_or_lt with rfl | rv
  · exact .base _ _ _
  have A := D.next_parent hreg G K jh
  have jt := jh.trans G.bound
  have Dm := D.immediate hreg U Rows
  apply stop_from_first_inactive hreg U A (.inr Mr) rv (vc.trans_lt K.lt) jt jl.le (.inl jl)
  · exact fun _ _ zv Z => D.active_stop hreg U G M Rows Z (zv.trans vc) K.lt jt jl
  intro b rb S' R N u _ La H
  have bc := ((reach_le R).trans vc).lt_of_ne (fun e => S' ⟨_, e.symm ▸ D.second⟩)
  have bk := (D.second.le_of_lt bc).lt_of_ne (fun e => S' ⟨_, e.symm ▸ D.first⟩)
  have bw := D.first.le_of_lt bk
  obtain ⟨s, Z⟩ := Dm.geometry hreg U PB J D.bound b rb.le bc S' _ La H
  have sw : s < w := by
    by_contra! z
    have RR := (show Reach b s from Z.top.1).lower bw z
    have db := Mr.choose_spec.1.trans rb
    exact N ((ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt)) RR db.le).resolve_left db.ne')
  exact ⟨s, Z.top, local_source_relative hreg U Z (sw.trans (D.first.lt.trans D.second.lt)) La.low N⟩

#print axioms InnerSeal.immediate
#print axioms InnerSeal.active_stop
#print axioms InnerSeal.next_parent
#print axioms InnerSeal.stop_all
end LogicUnity.CrossRepo.DotJointPinsAccumulationInnerStops
