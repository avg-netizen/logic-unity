import LogicUnity.CrossRepo.JointPinsClosureSkipExtend

/-! Generalized skip base: no finite active-base tests are required below the cutoff. -/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {n : ℕ} {m s : Ω} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}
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

variable {z₀ : Ω}

/-- Unified protection invariant on the half-open interval `[d, r)`,
subsuming `[d, d⁺)`, every sealed interval `[d, c⁺)`, and every accumulating
limit `[d, sup cᵢ)`. -/
structure ThinProtectedBelow (z₀ d r t δ : Ω) : Prop where
  low : d < r
  bound : r ≤ t
  closed : ∀ ⦃u w⦄, d < u → u < r → Reach u w → w < r
  level : ∀ ⦃x⦄, d ≤ x → x < r → ∃ c, x ≤ c ∧ c < r ∧ PrefixLevel d c
  stop : ∀ ⦃v j l⦄, d ≤ v → v < r → r ≤ j → (j < l ∨ (j = l ∧ ¬Step j)) → ChainStop d d v l
  fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → r ≤ y n →
    Marked (Response n x y E E) (y n) d d → i < n → d ≤ x i → x i < r → x i = y i

theorem ThinProtectedBelow.of_base (U : QuietObstruction q d t δ) (K : d ⋖ r) :
    ThinProtectedBelow z₀ d r t δ where
  low := K.lt
  bound := le_of_not_gt (K.2 U.lt)
  closed := fun _ _ du ur _ => (du.not_ge (K.le_of_lt ur)).elim
  level := fun _ _ xr => ⟨d, K.le_of_lt xr, K.lt, PrefixLevel.base d⟩
  stop := fun _ _ _ dv vr _ _ => (le_antisymm (K.le_of_lt vr) dv) ▸ ChainStop.base d d _
  fixed := fun _ _ _ _ e _ _ Md s dx xr =>
    marked_finite e Md s.le ((le_antisymm (K.le_of_lt xr) dx) ▸ FiniteLayer.base d)

theorem ThinProtectedBelow.of_through (D : ProtectedThrough d c t δ) (K : c ⋖ r) :
    ThinProtectedBelow z₀ d r t δ where
  low := D.low.trans_lt K.lt
  bound := le_of_not_gt (K.2 D.high)
  closed := fun _ _ du ur R => (D.closed du (K.le_of_lt ur) R).trans_lt K.lt
  level := fun _ _ xr => ⟨c, K.le_of_lt xr, K.lt, D.level⟩
  stop := fun _ _ l dv vr rj JL => by
    have rl : r < l := by
      rcases JL with jl | ⟨rfl, N⟩
      · exact rj.trans_lt jl
      · exact rj.lt_of_ne fun e => N ⟨c, e ▸ K⟩
    exact D.stop dv (K.le_of_lt vr) K.lt rl
  fixed := fun _ _ _ _ e V ry Md s dx xr =>
    D.fixed e V (K.lt.trans_le ry) Md s dx (K.le_of_lt xr)

theorem ThinProtectedBelow.of_limit
    (NE : ∃ r', r' < r ∧ ThinProtectedBelow z₀ d r' t δ)
    (Lim : ∀ x < r, ∃ r', x < r' ∧ r' < r ∧ ThinProtectedBelow z₀ d r' t δ)
    (B : r ≤ t) :
    ThinProtectedBelow z₀ d r t δ where
  low := by
    obtain ⟨r', r'r, P⟩ := NE
    exact P.low.trans r'r
  bound := B
  closed := fun _ _ du ur R => by
    obtain ⟨r', ur', r'r, P⟩ := Lim _ ur
    exact (P.closed du ur' R).trans r'r
  level := fun _ dx xr => by
    obtain ⟨r', xr', r'r, P⟩ := Lim _ xr
    obtain ⟨c, xc, cr', L⟩ := P.level dx xr'
    exact ⟨c, xc, cr'.trans r'r, L⟩
  stop := fun _ j l dv vr rj JL => by
    obtain ⟨r', vr', r'r, P⟩ := Lim _ vr
    have r'l : r' < l := by
      rcases JL with jl | ⟨rfl, _⟩
      · exact r'r.trans (rj.trans_lt jl)
      · exact r'r.trans_le rj
    exact P.stop dv vr' le_rfl (.inl r'l)
  fixed := fun _ _ _ _ e V ry Md s dx xr => by
    obtain ⟨r', xr', r'r, P⟩ := Lim _ xr
    exact P.fixed e V (r'r.le.trans ry) Md s dx xr'

theorem ThinProtectedBelow.of_protected (P : ProtectedBelow z₀ d r t δ) :
    ThinProtectedBelow z₀ d r t δ :=
  ⟨P.low, P.bound, P.closed, P.level, P.stop, P.fixed⟩

include hreg in
theorem ThinProtectedBelow.not_top (U : QuietObstruction q d t δ)
    (P : ThinProtectedBelow z₀ d t t δ) : False := by
  obtain ⟨n, x, y, i, e, H, V, s, G, m, Y⟩ := QuietObstruction.high_witness U
  have W := H.trans_le (e.shape.le _ le_rfl)
  have L := U.limit.1.trans G
  have Z := (U.minimal.local_lower hreg U.base e H V s L m Y).1
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra N
    exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
      (G.trans m).le Y N).motion).2 Z W
  exact m.ne (P.fixed e V W.le Md s G.le (m.trans_le Y))

include hreg in
theorem ThinProtectedBelow.strict (U : QuietObstruction q d t δ)
    (P : ThinProtectedBelow z₀ d r t δ) : r < t :=
  P.bound.lt_of_ne fun e => ThinProtectedBelow.not_top hreg U (e ▸ P)

theorem ThinProtectedBelow.source_above (P : ThinProtectedBelow z₀ d r t δ)
    (Rj : r ≤ j) (du : d < u) (R : Reach u j) : r ≤ u :=
  le_of_not_gt fun ur => Rj.not_gt (P.closed du ur R)

theorem ThinProtectedBelow.parent_above (P : ThinProtectedBelow z₀ d r t δ)
    (Rj : r ≤ j) (D : ChainActive z₀ d p) (A : ReachParent p j) :
    p = d ∨ r ≤ p :=
  D.low.eq_or_lt.elim (fun e => .inl e.symm) fun dp =>
    .inr (P.source_above Rj dp A.reach)

theorem ThinProtectedBelow.no_cofinal (P : ThinProtectedBelow z₀ d r t δ) :
    ¬ReachCofinal r r := by
  intro Q
  obtain ⟨u, du, ur, R⟩ := Q _ P.low
  exact (lt_irrefl r) (P.closed du ur R)

theorem ThinProtectedBelow.no_incoming (P : ThinProtectedBelow z₀ d r t δ) :
    ¬IncomingPin d r := by
  rintro ⟨b, Pin⟩
  exact (lt_irrefl r) (P.closed Pin.low Pin.lt Pin.reach)

include hreg in
theorem ThinProtectedBelow.parent_base (U : QuietObstruction q d t δ)
    (P : ThinProtectedBelow z₀ d r t δ) : ReachParent d r :=
  ⟨P.low, (U.limit.reach hreg U.lt.le).2.lower P.low.le P.bound,
    fun _ du ur R => (lt_irrefl r) (P.closed du ur R)⟩

theorem ThinProtectedBelow.later_move (P : ThinProtectedBelow z₀ d r t δ)
    (Rj : r ≤ j) (Cap : κ ≤ δ) (B : d ≤ p)
    (H : ActualMove z' d p j t κ n i x y) : r ≤ x i := by
  by_contra! xr
  exact H.move.ne (P.fixed H.row (H.bound.trans_le Cap) (Rj.trans H.roof)
    H.baseMarked H.index (B.trans H.parent) xr)

theorem ThinProtectedBelow.earlier_stop (P : ThinProtectedBelow z₀ d r t δ)
    (Rj : r ≤ j) (B : d ≤ p) (Pv : p ≤ v) (vr : v < r)
    (C' : j ≤ l) (N : j < l ∨ ¬Step j) : ChainStop d p v l := by
  have JL : j < l ∨ (j = l ∧ ¬Step j) := by
    rcases C'.eq_or_lt with rfl | jl
    · exact .inr ⟨rfl, N.resolve_left (lt_irrefl j)⟩
    · exact .inl jl
  obtain ⟨A, L, T⟩ := P.stop (B.trans Pv) vr Rj JL
  exact ⟨A, L, fun {_ _ _} I Q R => (T I Q R).trans B⟩

theorem ThinProtectedBelow.rows_before (P : ThinProtectedBelow z₀ d r t δ)
    (Rows : RowsFrom z₀ d r j t κ) (Ru : r ≤ u) (Uj : u ≤ j) :
    SourceRowsBefore z₀ d u t κ := by
  intro a au Ma R
  have ra := P.source_above Ru Ma.choose_spec.1 R
  exact Rows _ ra (au.trans_le Uj) (no_step_of_reach R au) Ma

theorem ThinProtectedBelow.repair (U : QuietObstruction q d t δ)
    (P : ThinProtectedBelow (o) d r t δ) (Ru : r ≤ u) (Uj : u < j)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l)
    (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ) (Rows : RowsFrom (o) d r j t κ) :
    WeakBandPlans (o) d d u k l c t κ :=
  repair_from_reaching_sources hreg U M K KL R T Lκ RS
    (P.rows_before Rows Ru Uj.le)

theorem ThinProtectedBelow.repair_standard (U : QuietObstruction q d t δ)
    (P : ThinProtectedBelow (o) d r t δ) (Ru : r ≤ u) (Uj : u < j)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l)
    (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ) (Rows : RowsFrom (o) d r j t κ) :
    RepairPlans (o) d u k l c t κ :=
  (P.repair hreg U Ru Uj M K KL R T Lκ RS Rows).standard

theorem ThinProtectedBelow.exists_max_of_family
    (S : Set Ω) (NE : S.Nonempty) (Sub : ∀ r ∈ S, ThinProtectedBelow (o) d r t δ) :
    ∃ r', ThinProtectedBelow (o) d r' t δ ∧ (∀ r ∈ S, r ≤ r') ∧
      (r' ∈ S ∨ (¬Step r' ∧ ∀ x < r', ∃ r ∈ S, x < r ∧ r < r')) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let UB := {z | ∀ r ∈ S, r ≤ z}
  have UBne : UB.Nonempty := ⟨t, fun _ hr => (Sub _ hr).bound⟩
  obtain ⟨r', hr', Min⟩ := (@wellFounded_lt Ω _ _).has_min UB UBne
  have B : r' ≤ t := le_of_not_gt (Min t fun _ hr => (Sub _ hr).bound)
  by_cases Mem : r' ∈ S
  · exact ⟨r', Sub _ Mem, hr', .inl Mem⟩
  have Lim : ∀ x < r', ∃ r ∈ S, x < r ∧ r < r' := by
    intro x xr'
    have NotUB : ¬(∀ r ∈ S, r ≤ x) := fun h => Min x h xr'
    push Not at NotUB
    obtain ⟨r, hr, xr⟩ := NotUB
    exact ⟨r, hr, xr, (hr' r hr).lt_of_ne fun e => Mem (e ▸ hr)⟩
  have NE' : ∃ r < r', ThinProtectedBelow (o) d r t δ := by
    obtain ⟨r₀, hr₀⟩ := NE
    exact ⟨r₀, (hr' r₀ hr₀).lt_of_ne fun e => Mem (e ▸ hr₀), Sub _ hr₀⟩
  have NStep : ¬Step r' := by
    rintro ⟨w, K⟩
    obtain ⟨r, _, wr, rr'⟩ := Lim w K.lt
    exact K.2 wr rr'
  exact ⟨r', ThinProtectedBelow.of_limit NE' (fun x hx => by
    obtain ⟨r, hr, xr, rr'⟩ := Lim x hx
    exact ⟨r, xr, rr', Sub _ hr⟩) B, hr', .inr ⟨NStep, Lim⟩⟩

#print axioms ThinProtectedBelow.of_base
#print axioms ThinProtectedBelow.of_limit
#print axioms ThinProtectedBelow.not_top
#print axioms ThinProtectedBelow.repair
#print axioms ThinProtectedBelow.exists_max_of_family

end LogicUnity.CrossRepo.JointPinsClosure
