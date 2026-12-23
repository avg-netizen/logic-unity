import LogicUnity.CrossRepo.DotJointPinsAccumulationThinGeometry
import LogicUnity.CrossRepo.DotJointPinsAccumulationRoof

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationThinSeal
open JointPinsClosure DotJointPinsAccumulationRoof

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

/-- A fixed-base level over the skipped region. A source above d that
reaches strictly above h must lie strictly above h. -/
structure Separator (d r h : Ω) : Prop where
  low : d ≤ h
  cutoff : ∀ u, h < u → r ≤ u
  above : ∀ ⦃b v⦄, h < v → d < b → Reach b v → h < b

theorem successor_separator (K : h ⋖ r₀) (dH : d ≤ h)
    (PB : ThinProtectedBelow (o) d r₀ t δ) : Separator d r₀ h :=
  ⟨dH, fun _ hu => le_of_not_gt (K.2 hu), by
    intro b v hv db R
    exact K.lt.trans_le (PB.source_above (le_of_not_gt (K.2 hv)) db R)⟩

theorem horizon_separator
    (PB : ThinProtectedBelow (o) d r₀ t δ)
    (G : SourceGeometry (o) d d r₀ t δ h) : Separator d r₀ h :=
  ⟨G.parent.lt.le.trans G.longer.le, fun _ hu => G.longer.le.trans hu.le, by
    intro b v hv db R
    by_contra! bh
    have rb : r₀ ≤ b := PB.source_above (G.longer.le.trans hv.le) db R
    exact hv.not_ge (G.top.2 (reach_trans ((show Reach r₀ h from G.top.1).lower rb bh) R))⟩
theorem long_pin_block_fixed (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Act₀ : PrefixLevel d c₀) (C0step : ∀ u, c₀ < u → r₀ ≤ u) (C0a : c₀ < a)
    (Rows : RowsFrom (o) d r₀ a t δ)
    (P : DirectPin a w c) (R : Reach a c) (AW : a < w) (WK : w < k) (KC : k < c)
    (T : c ≤ t) : BlockThrough d d a c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, G⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨A₀, A₀L, A₀T⟩ := Act₀
  have da := M.choose_spec.1
  have WC := WK.trans KC
  have AC := AW.trans WC
  have PC := le_of_not_gt (G.2 AC)
  have Z := QuietObstruction.direct hreg U (M.choose_spec.trim G) (PC.trans T)
  refine ⟨{d, c₀, a, p, w, k, c} ∪ A₀, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [(da.trans AC).le, (C0a.trans AC).le, AC.le, PC, WC.le, KC.le, le_rfl,
      (A₀L _ m).trans (C0a.trans AC).le]
  intro F I l f D fd _
  have dF : d ∈ F := I (by simp)
  have c0F : c₀ ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  by_contra! fa
  have fc0 : c₀ ≤ f c₀ := A₀T F (Finset.subset_union_right.trans I) l d f D
    (fun z hz zd => zd.eq_or_lt.elim (fun e => e.symm ▸ fd) (D.fix _ hz))
  have rfa : r₀ ≤ f a := C0step _ (fc0.trans_lt (D.mono _ c0F _ aF C0a))
  have A := Z.map D dF aF pF
  rw [fd] at A
  have df := fd.symm.trans_lt (D.mono _ dF _ aF da)
  have U' : AnyMotion (o) d (f a) :=
    ⟨_, A.motion ((botElem_le hreg _).trans_lt U.limit.1) df⟩
  have X := P.map D aF wF cF
  have L := D.mono _ aF _ wF AW
  have Y : Reach (f a) (f c) := D.keep _ _ _ R (fun _ _ => ⟨aF, cF⟩)
  have V : f c ≤ t := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans df).le (fa.le.trans (AC.le.trans T))) Y)
  have I' := source_row_forces_pin_step hreg U X df.le L V
    (Rows _ rfa fa (no_step_of_reach X.reach L) U')
  exact I'.2 (D.mono _ wF _ kF WK) (D.mono _ kF _ cF KC)

theorem interior_sealed_fixed (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ) (Ra : r₀ < a) (M : AnyMotion (o) d a)
    (Act₀ : PrefixLevel d c₀) (C0step : ∀ u, c₀ < u → r₀ ≤ u) (C0a : c₀ < a)
    (I : InteriorE d a t δ) (Rows : RowsFrom (o) d r₀ a t δ) :
    ∃ w k c, SealedInterior d a w k c t := by
  obtain ⟨n, x, y, i, w, k, e, s, R, Y, V, AW, WY, K, KY, P, Ka, Md, Marks, Wm, First⟩ := I.witness
  obtain ⟨H, Pin, Ra', T⟩ := thin_skip_interior_roof_exact hreg U M I.reachLimit I.origins
    (PB.rows_before Rows Ra.le le_rfl) e V s R Y AW WY K KY P Ka Md Marks Wm First
  exact ⟨w, k, y n, M.choose_spec.1, AW, K, H, P, Pin, Ra', T,
    long_pin_block_fixed hreg U M Act₀ C0step C0a Rows Pin Ra' AW K.lt H.lt T, I.origins⟩


theorem thin_sealed_roof_least_fixed (U : QuietObstruction q d t δ)
    (dl : d ≤ l) (L : PrefixLevel d l) (rL : ∀ z, l < z → r₀ ≤ z)
    (D : SealedInterior d a w k c t) (Rows : RowsFrom (o) d r₀ a t δ) :
    ∀ v < c, ¬PinIntervalAbove d l v := by
  rintro v VC Hv
  obtain ⟨b, B, Min⟩ := (@wellFounded_lt Ω _ _).has_min {z | PinIntervalAbove d l z} ⟨v, Hv⟩
  have H := (le_of_not_gt (Min _ Hv)).trans_lt VC
  have T := fixed_level_to_roof_test
    (pin_interval_prefix_fixed hreg U dl L (H.le.trans D.bound) B
      (fun _ g m => Min _ m g)) (dl.trans (by
        obtain ⟨u, p, z, m, lu, _, _, uz, zm, mb, _, _⟩ := B
        exact (lu.trans (uz.trans (zm.trans mb))).le))
  have ba := lt_of_not_ge fun h => H.not_ge (T.seals D.low h le_rfl D.reach)
  obtain ⟨r', p, z, m, lr, _, P₀, rz, zm, mb, P, _⟩ := B
  have ra := (rz.trans (zm.trans mb)).trans ba
  have dr := dl.trans_lt lr
  have A : AnyMotion (o) d r' := ⟨_, P₀.motion ((botElem_le hreg _).trans_lt U.limit.1) dr⟩
  have Z := source_row_forces_pin_step hreg U P dr.le rz (H.le.trans D.bound)
    (Rows _ (rL _ lr) ra (no_step_of_reach P.reach rz) A)
  exact Z.2 zm mb

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (PB : ThinProtectedBelow (botElem hreg) d r₀ t δ)
  (S : Separator d r₀ h) (Ra : r₀ < a)
  (Hol : PrefixLevel d h) (ha : h < a)
  (M : AnyMotion (botElem hreg) d a) (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometryFrom (botElem hreg) d r₀ a t δ)
  (Rows : RowsFrom (botElem hreg) d r₀ a t δ)

include hreg U J PB S Ra Hol ha M D Early Rows in
theorem outer_active_stop (C' : c < j) (J' : j ≤ t) (V : j < l)
    (Act : ChainActive (o) d v) (X : v ≤ c) : ChainStop d d v l := by
  classical
  have ra := Ra
  have ac := reach_le D.reach
  have dc := D.low.le.trans ac
  have dh := S.low
  rcases le_or_gt v h with vh | hv
  · obtain ⟨r', rr', r'a, R, W⟩ := D.thin_entry_from hreg U J PB ra Early Rows
    have hr' := S.above (ha.trans_le ac) W.parent.lt R
    exact thin_skip_geometry_stops hreg U PB (W.bound.trans_lt U.base.bound) W.parent W.active rr'
      W.bound W.earlier W.controls.rows Act.low (vh.trans_lt hr')
      ((reach_le R).trans (C'.trans V).le) (.inl ((reach_le R).trans_lt (C'.trans V)))
  have Long := D.interval_above hreg U ha M
  have Min := thin_sealed_roof_least_fixed hreg U dh Hol S.cutoff D Rows
  obtain ⟨A, AL, AT⟩ := pin_interval_above_test hreg U dh D.bound Long Min
  refine ⟨{d,c,j} ∪ A, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m
    exacts [dc.trans_lt (C'.trans V), C'.trans V, V, (AL _ m).trans_lt (C'.trans V)]
  intro F s f I P R
  by_contra! db
  have hb := S.above hv db R
  have Z := AT (Finset.subset_union_right.trans I) P (Act.before hreg R db.le) hb
  have DC := (U.limit.reach hreg U.lt.le).2.lower (dc.trans C'.le) J'
  have FR : Reach (f d) (f j) := P.keep _ _ _ DC (fun _ _ => ⟨I (by simp), I (by simp)⟩)
  exact (Z.trans_lt (P.mono _ (I (by simp)) _ (I (by simp)) C')).not_ge
    (D.test.isolates D.low D.reach db ((reach_le R).trans X) FR)

include hreg U J PB S Ra Hol ha M D Early Rows in
theorem outer_stop_all
    (Dv : d ≤ v) (X : v ≤ c) (C' : c < j) (V : j < l) :
    ChainStop d d v l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Ra := Ra
  rcases lt_or_ge v r₀ with vr | rv
  · exact PB.stop Dv vr (Ra.le.trans ((reach_le D.reach).trans C'.le)) (.inl V)
  rcases Dv.eq_or_lt with rfl | dv
  · exact .base _ _ _
  obtain ⟨r, K⟩ := exists_covBy_of_noMaxOrder c
  have JT := le_of_not_gt (K.2 (D.strict hreg U M))
  have rl := (le_of_not_gt (K.2 C')).trans_lt V
  have A := D.test.next_parent D.low D.reach K
    ((U.limit.reach hreg U.lt.le).2.lower (dv.le.trans (X.trans K.le)) JT)
  apply stop_from_first_inactive hreg U A (.inl rfl) dv (X.trans_lt K.lt) JT rl.le (.inl rl)
  · exact fun _ _ h m => outer_active_stop hreg U J PB S Ra Hol ha M D Early Rows K.lt JT rl m (h.trans X)
  intro b db S' R N u _ L H
  have rb : r₀ ≤ b := PB.source_above rv db R
  have bc := ((reach_le R).trans X).lt_of_ne (fun e => S' ⟨_, e.symm ▸ D.second⟩)
  have bk := (D.second.le_of_lt bc).lt_of_ne (fun e => S' ⟨_, e.symm ▸ D.first⟩)
  have bw := D.first.le_of_lt bk
  obtain ⟨s, Z⟩ := ((show ThinImmediateBetween (o) d r₀ c from D.immediate_from hreg U Ra Rows)).geometry hreg U PB J D.bound b rb bc S' _ L H
  have sw : s < w := by
    by_contra! h
    have RR := (show Reach b s from Z.top.1).lower bw h
    exact N ((ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt)) RR db.le).resolve_left db.ne')
  exact ⟨s, Z.top, local_source_relative hreg U Z (sw.trans (D.first.lt.trans D.second.lt)) L.low N⟩



include hreg U S Hol ha M D Rows in
theorem outer_prefix_level : PrefixLevel d c :=
  pin_interval_prefix_fixed hreg U S.low Hol D.bound
    (D.interval_above hreg U ha M)
    (thin_sealed_roof_least_fixed hreg U S.low Hol S.cutoff D Rows)

include hreg U S Hol ha M D Rows in
theorem outer_roof_test : BlockThrough d d c c :=
  fixed_level_to_roof_test (outer_prefix_level hreg U S Hol ha M D Rows) (D.low.le.trans (reach_le D.reach))
include hreg U J PB S Ra Hol ha M D Early Rows in
theorem outer_high_above
    (e : E n x y) (H : t < x n) (V : y n < δ) (s : i < n)
    (G : d < x i) (m : x i < y i) (Y : y i ≤ t) : c < x i := by
  classical
  have W := H.trans_le (e.shape.le _ le_rfl)
  have R := (U.limit.reach hreg U.lt.le).2
  have L := U.limit.1.trans G
  have Z := (U.minimal.local_lower hreg U.base e H V s L m Y).1
  have Mark : Marked (Response n x y E E) (y n) d d := by
    by_contra N
    exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
      (G.trans m).le Y N).motion).2 Z W
  obtain ⟨r', _, _, Rc, B⟩ := D.thin_entry_from hreg U J PB Ra Early Rows
  have RX : r' ≤ x i := by
    refine le_of_not_gt fun k => ?_
    have A : SourceMark d d n x y := ⟨Mark, fun _ P => (P.lt.not_ge P.low.le).elim⟩
    have E' := B.bound.trans_lt W
    rcases thin_skip_window_fixed_or_escape hreg B e V E'.le (.inl E') s G.le k
        (R.lower (G.trans m).le Y) Y Mark A with E' | X
    exacts [m.ne E', X.step.2 Z W]
  by_contra! X
  refine m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s L X ?_)
  intro F FL
  have CT := D.strict hreg U M
  obtain ⟨B', BL, BT⟩ := outer_roof_test hreg U S Hol ha M D Rows
  let Z' := insert q (B'.filter (· < d))
  have NE := Finset.insert_nonempty q (B'.filter (· < d))
  have J' : Z'.max' NE < d := (Finset.mem_insert.mp (Z'.max'_mem NE)).elim
    (fun h => h.trans_lt U.limit.1) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨p, zp, pd, _, Reg⟩ := U.limit.2 _ J'
  have qp := (Z'.le_max' _ (Finset.mem_insert_self _ _)).trans_lt zp
  obtain ⟨A, AL, AT⟩ := Mark
  let T := {q, d, r', c, t, y i} ∪ (A ∪ (B' ∪ F))
  have dr := B.parent.lt
  obtain ⟨I, f, P, N, E', ft⟩ :=
    DotJointPinsReachLimitHighTopRespond.high_respond_fixing_region_top hreg U.minimal Reg
      e H V s (pd.trans G) m Y T (by
        intro z h
        simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | h | h | h
        exacts [U.base.lt.trans W, U.lt.trans W, B.bound.trans_lt W, CT.trans W, W, Y.trans_lt W,
          AL _ h, (BL _ h).trans_lt (CT.trans W), (FL _ h).trans_lt (CT.trans W)])
  have dI : d ∈ I := E' (by simp [T])
  have rI : r' ∈ I := E' (by simp [T])
  have cI : c ∈ I := E' (by simp [T])
  have tI : t ∈ I := E' (by simp [T])
  have yI : y i ∈ I := E' (by simp [T])
  have fy := P.pin _ s.le yI
  have fr := (N.mono _ rI _ yI (RX.trans_lt m)).trans_eq fy
  have fd := AT _ _ P (fun _ l => E' (by simp [T, l]))
  have RT : Reach (f d) t := ft ▸ N.keep _ _ _ R (fun _ _ => ⟨dI, tI⟩)
  have RI : Reach (f r') (f c) := N.keep _ _ _ Rc (fun _ _ => ⟨rI, cI⟩)
  have df := fd.trans_lt (N.mono _ dI _ rI dr)
  have U' := D.test.isolates D.low D.reach df (fr.le.trans X) RI
  have fd' := (fd.eq_or_lt.resolve_right fun h =>
    CT.not_ge (D.test.isolates D.low D.reach h
      ((N.mono _ dI _ rI dr).le.trans (fr.le.trans X)) RT)).symm
  have Q' := N.restrict (show B' ⊆ I from fun _ h => E' (by simp [T, h]))
  have Q'' : PosCopy (x n) d B' f := ⟨Q'.mono, fun _ l h => Q'.fix _ l
    ((Z'.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨l, h⟩))).trans_lt zp),
    Q'.bound, Q'.keep⟩
  have fc := le_antisymm U' (BT _ (Finset.Subset.refl _) _ _ Q'' fd' fd)
  exact ⟨f, (show PosCopy (x n) q I f from
    ⟨N.mono, fun _ l h => N.fix _ l (h.trans qp), N.bound, N.keep⟩).restrict
      (fun _ l => E' ((Finset.mem_insert.mp l).elim (fun h => by simp [T, h])
        (fun h => by simp [T, h]))), N.fix _ (E' (by simp [T])) qp, fy, fc⟩

include hreg U J PB S Ra Hol ha M D Early Rows in
theorem outer_no_over_above : NoOver d c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro l u v N X CL
  have Y := (outer_prefix_level hreg U S Hol ha M D Rows).blocks (age_motion N) X
  have YT := Y.trans D.bound
  have R := (U.limit.reach hreg U.lt.le).2
  rcases lt_or_ge t l with h | h
  · obtain ⟨b, H⟩ := exists_covBy_of_noMaxOrder t
    have Z : IsGreatest {z | Reach d z} t := ⟨R, fun _ g => U.base.top.2 (reach_trans
      (Reach.lower U.base.top.1 U.limit.1.le U.lt.le) g)⟩
    have P := clip_above_base Z H N YT h
    exact X.not_gt (outer_high_above hreg U J PB S Ra Hol ha M D Early Rows P.2 H.lt (U.room le_rfl H)
      (i := 1) (by decide) P.lo P.1 YT)
  obtain ⟨r', _, _, Rc, B⟩ := D.thin_entry_from hreg U J PB Ra Early Rows
  have RX : r' ≤ u := by
    refine le_of_not_gt fun g => ?_
    have Mark := QuietObstruction.anchored hreg U le_rfl N (h.trans_lt U.base.bound) YT
    have A : SourceMark d d 2 (triple d u l) (triple d v l) :=
      ⟨Mark, fun _ P => (P.lt.not_ge P.low.le).elim⟩
    have W := (reach_le Rc).trans_lt CL
    rcases thin_skip_window_fixed_or_escape hreg B N.2 (h.trans_lt U.base.bound) W.le (.inl W)
        (i := 1) (by decide) N.lo.le g (R.lower (N.lo.trans N.1).le YT) YT Mark A with E' | E'
    · exact N.1.ne E'
    have I := E'.unmarked
    obtain ⟨z, Z', P, _⟩ := I
    have Z : v = c := Y.eq_or_lt.resolve_right fun p => E'.step.2 p CL
    change PinnedFrom d z v at P
    rw [Z] at P
    rcases Z'.eq_or_lt with rfl | g
    · exact B.parent.no_cofinal P.cofinal
    exact B.parent.gap _ P.low g (P.reach.lower g.le (reach_le Rc))
  refine N.1.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 N.2 (i := 1) (by decide)
    (U.limit.1.trans N.lo) X ?_)
  intro F FL
  obtain ⟨A, AL, AT⟩ := outer_roof_test hreg U S Hol ha M D Rows
  let G := {d, r', c, q, v} ∪ (A ∪ F)
  have dr := B.parent.lt
  have rc := reach_le Rc
  obtain ⟨f, P⟩ := N.2.respond G (by
    intro z m
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl) | m | m
    exacts [dr.trans (rc.trans_lt CL), rc.trans_lt CL, CL, U.limit.1.trans (dr.trans (rc.trans_lt CL)),
      N.hi, (AL _ m).trans_lt CL, (FL _ m).trans_lt CL])
  have Q : PosCopy l d G f := ⟨P.mono, P.fix, P.bound, P.keep⟩
  have rG : r' ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  have vG : v ∈ G := by simp [G]
  have fd : f d = d := P.pin 0 (by decide) (show d ∈ G from by simp [G])
  have fy : f v = u := P.pin 1 (by decide) vG
  have df := fd.symm.trans_lt (Q.mono _ (by simp [G]) _ rG dr)
  have fr := (Q.mono _ rG _ vG (RX.trans_lt N.1)).trans_eq fy
  have I : Reach (f r') (f c) := Q.keep _ _ _ Rc (fun _ _ => ⟨rG, cG⟩)
  have fc := le_antisymm (D.test.isolates D.low D.reach df (fr.le.trans X) I)
    (AT _ (fun _ m => by simp [G, m]) _ _ Q fd fd.ge)
  have Q' : PosCopy l q G f := ⟨Q.mono, fun _ m h => Q.fix _ m (h.trans U.limit.1), Q.bound, Q.keep⟩
  have T : insert v F ⊆ G := fun _ m => (Finset.mem_insert.mp m).elim
    (fun h => by simp [G, h]) (fun h => by simp [G, h])
  exact ⟨f, Q'.restrict T, Q.fix _ (by simp [G]) U.limit.1, fy, fc⟩

include hreg U J PB S Ra Hol ha M D Early Rows in
theorem outer_fixed_above (e : E n x y) (V : c < y n)
    (Z : FixThrough d n x y) (s : i < n) (X : x i ≤ c) : x i = y i := by
  rcases le_or_gt (x i) d with g | g
  · exact Z.lock e s g
  exact (e.shape.le _ s.le).eq_or_lt.resolve_right fun h =>
    outer_no_over_above hreg U J PB S Ra Hol ha M D Early Rows _ _ _ (Z.relative_motion e s g h) X V


section Drop
variable (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
  (m : x i < y i) (C' : c < y n) (Md : Marked (Response n x y E E) (y n) d d)

include hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md

theorem outer_drop_above_horizon : h < x i := by
  by_contra! xh
  obtain ⟨r', rr', _, R, W⟩ := D.thin_entry_from hreg U J PB Ra Early Rows
  have hr' := S.above (ha.trans_le (reach_le D.reach)) W.parent.lt R
  have Ry := (reach_le R).trans_lt C'
  have Stop := thin_skip_geometry_stops hreg U PB (W.bound.trans_lt U.base.bound) W.parent W.active rr'
    W.bound W.earlier W.controls.rows g (xh.trans_lt hr') Ry.le (.inl Ry)
  obtain ⟨A, AL, AT⟩ := Stop
  have N : ¬FixThrough d n x y := fun z =>
    m.ne (outer_fixed_above hreg U J PB S Ra Hol ha M D Early Rows e C' z s X)
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans g) (X.trans D.bound)
  obtain ⟨_, _, P, B, _, R', _⟩ :=
    rising_replies hreg U e V s (g.trans_lt m) Y Md N A AL
  exact B.not_ge (AT (Finset.Subset.refl _) P R')

end Drop


section MarkedDrop

variable (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
  (m : x i < y i) (C' : c < y n) (Md : Marked (Response n x y E E) (y n) d d)

include hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md

theorem outer_rising_above (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      d < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i ∧
      f c ≤ c ∧ (ChainActive (o) d (f d) → f c = c) := by
  classical
  obtain ⟨A, H, T⟩ := pin_interval_above_test hreg U S.low D.bound (D.interval_above hreg U ha M) (thin_sealed_roof_least_fixed hreg U S.low Hol S.cutoff D Rows)
  have dc := D.low.trans_le (reach_le D.reach)
  have N : ¬FixThrough d n x y := fun z => m.ne (outer_fixed_above hreg U J PB S Ra Hol ha M D Early Rows e C' z s X)
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans g) (X.trans D.bound)
  let G := {d, c} ∪ (A ∪ F)
  obtain ⟨f, P, Q, B, Z, R, I⟩ := rising_replies hreg U e V s (g.trans_lt m) Y Md N G (by
    intro z b
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
    rcases b with (rfl | rfl) | b | b
    exacts [dc.trans C', C', (H _ b).trans_lt C', L _ b])
  have W : Reach (f d) (f c) := Q.keep _ _ _ ((U.limit.reach hreg U.lt.le).2.lower dc.le D.bound)
    (fun _ _ => ⟨by simp [G], by simp [G]⟩)
  have K := D.test.isolates D.low D.reach B (Z.le.trans X) W
  have F' : F ⊆ G := fun _ b => by simp [G, b]
  have G' := Q.restrict F'
  exact ⟨f, ⟨G'.mono, fun _ b => P.fix _ (F' b), fun _ h b => P.pin _ h (F' b), G'.bound, G'.keep⟩,
    G', B, Z, R, I, K, fun h => le_antisymm K (T (fun _ b => by simp [G, b]) Q h (S.above (outer_drop_above_horizon hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md) B R))⟩

theorem outer_no_stop_above : ¬ChainStop d d (x i) (y n) := by
  rintro ⟨A, H, T⟩
  obtain ⟨_, _, P, L, _, R, _⟩ := outer_rising_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md A H
  exact L.not_ge (T (Finset.Subset.refl _) P R)

theorem outer_input_above : w ≤ y i := by
  classical
  by_contra! h
  have qx := U.limit.1.trans_le g
  have yc := h.trans (D.first.lt.trans D.second.lt)
  have L : Motion q c (x i) (y i) := by
    refine ⟨m, unfold_E.mpr ⟨trip_shape qx m.le yc, ?_⟩⟩
    intro F low
    let G := {c, q} ∪ F
    have I : F ⊆ G := Finset.subset_union_right
    have cG : c ∈ G := by simp [G]
    obtain ⟨f, _, P, _, _, _, Y, Z, _⟩ := outer_rising_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md G (by
      intro z b
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
      rcases b with (rfl | rfl) | b
      exacts [C', qx.trans (X.trans_lt C'), (low _ b).trans C'])
    have T := P.restrict I
    refine ⟨f, T.mono, fun _ b h => T.fix _ b (h.trans U.limit.1), ?_,
      fun _ b => (P.mono _ (I b) _ cG (low _ b)).trans_le Z, T.keep⟩
    intro j h b
    interval_cases j
    exacts [P.fix q (by simp [G]) U.limit.1, Y, (lt_irrefl c (low _ b)).elim]
  exact quiet_pair_low (D.quiet hreg U M) D.first D.second L qx.le h

theorem outer_inactive_above : ¬AnyMotion (o) d (x i) := by
  classical
  intro A
  exact m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s (U.limit.1.trans_le g) X (by
    intro F L
    let G := insert q (insert (y i) F)
    have yc := e.shape.right _ _ s le_rfl
    obtain ⟨f, _, P, B, _, R, Y, _, H⟩ := outer_rising_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md G (by
      intro z b
      simp only [G, Finset.mem_insert] at b
      rcases b with rfl | rfl | b
      exacts [U.limit.1.trans ((g.trans_lt m).trans yc), yc, (L _ b).trans_lt C'])
    have P' : PosCopy (x n) q G f :=
      ⟨P.mono, fun _ b h => P.fix _ b (h.trans U.limit.1), P.bound, P.keep⟩
    exact ⟨f, P'.restrict (Finset.subset_insert _ _),
      P.fix _ (by simp [G]) U.limit.1, Y, H (ChainActive.before hreg (.inr A) R B.le)⟩))

theorem outer_output_above : x i < w := by
  classical
  by_contra! h
  have Q := D.pin.active hreg M D.pinLt
  have dc := D.low.trans_le (reach_le D.reach)
  have wc := D.first.lt.trans D.second.lt
  let G : Finset Ω := {d, w, k, c}
  have dG : d ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  have K : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, PosCopy (x n) d F f ∧ f (y i) = x i ∧ f c = c := by
    intro F L
    obtain ⟨u, _, E, B', _, S', I, Z'', H'⟩ := outer_rising_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
      (G ∪ F) (by
        intro z b
        rcases Finset.mem_union.mp b with b | b
        · simp only [G, Finset.mem_insert, Finset.mem_singleton] at b
          rcases b with rfl | rfl | rfl | rfl
          exacts [dc.trans C', wc.trans C', D.second.lt.trans C', C']
        exact L _ b)
    have P' := E.restrict (show G ⊆ G ∪ F from Finset.subset_union_left)
    have U' := D.first.le_of_lt ((P'.mono _ wG _ kG D.first.lt).trans_le
      (D.second.le_of_lt ((P'.mono _ kG _ cG D.second.lt).trans_le Z'')))
    exact ⟨u, E.restrict Finset.subset_union_right, I, H' (ChainActive.before hreg (.inr Q) (S'.lower
      ((P'.mono _ dG _ wG (D.low.trans D.pinLt)).le.trans U') h) B'.le)⟩
  exact m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s (U.limit.1.trans_le g) X (by
    intro F L
    obtain ⟨u, P, I, W⟩ := K (insert q (insert (y i) F)) (by
      intro z b
      simp only [Finset.mem_insert] at b
      rcases b with rfl | rfl | b
      exacts [U.limit.1.trans (dc.trans C'), e.shape.right _ _ s le_rfl, (L _ b).trans_lt C'])
    have Q' := P.restrict (show insert (y i) F ⊆ _ from Finset.subset_insert _ _)
    exact ⟨u, ⟨Q'.mono, fun _ b H => Q'.fix _ b (H.trans U.limit.1), Q'.bound, Q'.keep⟩,
      P.fix _ (by simp) U.limit.1, I, W⟩))

theorem outer_above_from : a < x i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have L := outer_input_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
  have N := outer_inactive_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
  by_contra! B
  have h := B.lt_of_ne fun e => N (e.symm ▸ M)
  rcases le_or_gt (y i) c with H | H
  · obtain ⟨z, Z, P⟩ := D.origins _ h
    have A := D.ancestor P
    have Y := P.lt.trans (D.pinLt.trans_le L)
    have R : Reach z (y i) := Reach.lower A.1 Y.le H
    have rz : r₀ ≤ z := PB.source_above Ra.le P.low P.reach
    have Q := Rows z rz P.lt (no_step_of_reach R Y) (P.above hreg M)
    rcases Q e V s Y.le (H.trans D.bound) R Md with G | W
    · exact m.ne (G.2 _ s.le Z.le)
    have E' := H.eq_or_lt.resolve_right fun u => W.step.2 u C'
    exact D.end_inactive hreg U (E' ▸ W.active)
  obtain ⟨r, K⟩ := exists_covBy_of_noMaxOrder c
  have R := (le_of_not_gt (K.2 H)).trans_lt (e.shape.right _ _ s le_rfl)
  exact outer_no_stop_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
    (outer_stop_all hreg U J PB S Ra Hol ha M D Early Rows g X K.lt R)

theorem outer_inside_from (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      a < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i ∧
      Reach (f d) (f c) ∧ f c < w ∧ ¬AnyMotion (o) d (f d) := by
  classical
  have B := outer_above_from hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
  have T := outer_output_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
  have W := outer_input_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
  have ac := reach_le D.reach
  let G := {d, a, w, k, c, y i} ∪ F
  have I : F ⊆ G := Finset.subset_union_right
  have dG : d ∈ G := by simp [G]
  have aG : a ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  obtain ⟨f, P, Q, df, fx, R, Y, _, A⟩ := outer_rising_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md G (by
    intro z b
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
    rcases b with (rfl | rfl | rfl | rfl | rfl | rfl) | b
    exacts [D.low.trans (ac.trans_lt C'), ac.trans_lt C', D.first.lt.trans (D.second.lt.trans C'),
      D.second.lt.trans C', C', e.shape.right _ _ s le_rfl, L _ b])
  have N : ¬ChainActive (o) d (f d) := by
    intro H
    have qa := U.limit.1.trans (df.trans (Q.mono _ dG _ aG D.low))
    have J' := (D.fixed_pair hreg (D.quiet hreg U M) Q aG wG (by simp [G]) cG
      qa.le ((botElem_le hreg _).trans_lt qa) (A H)).1
    exact T.not_ge (J'.ge.trans ((W.eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun e => (Q.mono _ wG _ (by simp [G]) e).le)).trans_eq Y))
  have RC : Reach (f d) (f c) := Q.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.le.trans ac) D.bound)
    (fun _ _ => ⟨dG, cG⟩)
  have S' := Q.restrict I
  refine ⟨f, ⟨S'.mono, fun _ b => P.fix _ (I b), fun _ h b => P.pin _ h (I b), S'.bound, S'.keep⟩,
    S', ?_, fx, R, Y, RC, ?_, fun h => N (.inr h)⟩
  · exact lt_of_not_ge fun h => N (ChainActive.before hreg (.inr M) (R.lower h B.le) df.le)
  exact lt_of_not_ge fun h => N (ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt))
    (RC.lower (fx.trans T).le h) df.le)

theorem outer_inner_failure_from :
    ∃ p b l, InnerFailure (o) d a p b (x i) l w := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have B := outer_above_from hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
  have W := outer_output_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
  have N := outer_inactive_above hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
  have od := (botElem_le hreg _).trans_lt U.limit.1
  have R := (U.limit.reach hreg U.lt.le).2
  obtain ⟨p, H⟩ := moving_maximum hreg od (R.lower g (X.trans D.bound))
  have L := H.greatest _ (D.reach.lower B.le X) M
  have dp := D.low.trans_le L
  have Mp := H.moves dp
  have px := (reach_le H.reaches).lt_of_ne fun t => N (t ▸ Mp)
  obtain ⟨b, pb, Gap, Rb⟩ := first_reaching px
  have A : ReachParent p b := ⟨pb, H.reaches.lower pb.le (reach_le Rb), Gap⟩
  have db := dp.trans pb
  have bx := reach_le Rb
  have Nb : ¬AnyMotion (o) d b := fun h => pb.not_ge (H.greatest _ Rb h)
  obtain ⟨l, Top⟩ := bounded_reach_top (fun z (h : Reach b z) =>
    D.test.isolates D.low D.reach db (bx.trans X) h)
  have Rl : Reach b l := Top.1
  have bl := reach_le Rl
  have lw : l < w := by
    by_contra! h
    exact Nb ((ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt))
      (Rl.lower (bx.trans W.le) h) db.le).resolve_left db.ne')
  have Fail : ¬RelativeBlock b l l := by
    rintro ⟨T, TL, Test⟩
    obtain ⟨r, K⟩ := exists_covBy_of_noMaxOrder l
    have rw := le_of_not_gt (K.2 lw)
    have wy := D.first.lt.trans (D.second.lt.trans C')
    let G := {d, b, l, r} ∪ T
    have dG : d ∈ G := by simp [G]
    have bG : b ∈ G := by simp [G]
    have rG : r ∈ G := by simp [G]
    obtain ⟨f, _, P, af, fx, Z, _, _, _, Q⟩ := outer_inside_from hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md G (by
      intro z h
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with (rfl | rfl | rfl | rfl) | h
      exacts [D.low.trans (D.pinLt.trans wy), bl.trans_lt (lw.trans wy), lw.trans wy,
        rw.trans_lt wy, (TL _ h).trans_lt (lw.trans wy)])
    have X' : b ≤ f d := by
      by_contra! h
      have L' := Z.lower h.le bx
      have Y := le_of_not_gt (fun g => A.gap _ g h L')
      exact Q ((ChainActive.before hreg (.inr Mp) (L'.lower Y pb.le)
        (D.low.trans af).le).resolve_left (D.low.trans af).ne')
    have Z' := Test _ Finset.subset_union_right _ _ _ P (X'.trans (P.mono _ dG _ bG db).le)
    have R' := R.lower (db.le.trans (bl.trans K.le))
      (rw.trans (D.first.le.trans (D.second.le.trans D.bound)))
    have T' : Reach (f d) (f r) := P.keep _ _ _ R' (fun _ _ => ⟨dG, rG⟩)
    exact (Z'.trans_lt (P.mono _ (by simp [G]) _ rG K.lt)).not_ge
      (Top.2 (reach_trans (Rb.lower X' fx.le) T'))
  exact ⟨p, b, l, A, Mp, L, Rb, Top, lw, bl.lt_of_ne (fun t => by subst l; exact Fail (.base _)), Nb, Fail⟩

end MarkedDrop


include hreg U J PB S Ra Hol ha M D Early Rows in
theorem outer_marked_fixed_above
    (e : E n x y) (V : y n < δ) (C' : c < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (g : d ≤ x i) (X : x i ≤ c) : x i = y i := by
  have Ra := Ra
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  obtain ⟨p, b, l, F⟩ := outer_inner_failure_from hreg U J PB S Ra Hol ha M D Early Rows e V s g X m C' Md
  obtain ⟨n', i', x', y', H, L⟩ := F.thin_move_from hreg U PB Ra D Rows
  exact ((show ThinImmediateBetween (o) d r₀ c from D.immediate_from hreg U Ra Rows)).no_move hreg U PB J D.bound (.inr F.active) F.parent
    (Ra.le.trans (F.above.trans F.parent.lt.le)) H
    (L.trans_lt (F.below.trans (D.first.lt.trans D.second.lt)))

include hreg U J PB S Ra Hol ha M D Early Rows in
theorem outer_protected_through : ProtectedThrough d c t δ :=
  ⟨D.low.le.trans (reach_le D.reach),
    D.strict hreg U M,
    outer_prefix_level hreg U S Hol ha M D Rows,
    fun {_ _} => D.test.isolates D.low D.reach,
    fun {_ _ _} => outer_stop_all hreg U J PB S Ra Hol ha M D Early Rows,
    fun {_ _ _ _} => outer_marked_fixed_above hreg U J PB S Ra Hol ha M D Early Rows⟩


#print axioms successor_separator
#print axioms horizon_separator
#print axioms interior_sealed_fixed
#print axioms outer_protected_through
end LogicUnity.CrossRepo.DotJointPinsAccumulationThinSeal
