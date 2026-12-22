import LogicUnity.CrossRepo.JointPinsClosureLocalSkip

/-!
# Open-interval protection and limit closure for JOINTPINS E

We unify the base point `d⁺`, every sealed closed interval `[d, c]` (viewed as
`[d, c⁺)`), and every accumulating limit `[d, r)` of sealed intervals under one
invariant `ProtectedBelow (o) d r t δ`.

The main structural results of this file are:
- `ProtectedBelow.of_base`: the initial open interval `[d, d⁺)` is protected.
- `ProtectedThroughAct.to_below`: every sealed interval with `ActiveLevel`
  gives `ProtectedBelow (o) d c⁺ t δ`.
- `ProtectedBelow.of_limit`: `ProtectedBelow` is closed under accumulating
  limits.
- `ProtectedBelow.not_top`: no `ProtectedBelow (o) d t t δ` can reach `t`
  in a `QuietObstruction q d t δ`.
- `ProtectedBelow.repair`, `ProtectedBelow.later_move`,
  `ProtectedBelow.earlier_stop`, `ProtectedBelow.parent_above`,
  `ProtectedBelow.parent_base`: the skip lemmas needed to lift the local
  no-move and window engine past `[d, r)`.
-/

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

/-- A finite test at `c` that remains valid even when the base `d` moves
to any `ChainActive` image `f d`. -/
def ActiveLevel (z₀ d c : Ω) : Prop :=
  ∃ A : Finset Ω, (∀ w ∈ A, w ≤ c) ∧
    ∀ ⦃F l f⦄, A ⊆ F → PosCopy l d F f → ChainActive z₀ d (f d) → c ≤ f c

theorem ActiveLevel.base (z₀ d : Ω) : ActiveLevel z₀ d d :=
  ⟨∅, by simp, fun {_ _ _} _ _ A => A.low⟩

theorem ActiveLevel.to_prefixLevel (H : ActiveLevel z₀ d c) (dc : d ≤ c) :
    PrefixLevel d c := by
  classical
  obtain ⟨A, AL, AT⟩ := H
  refine ⟨insert d A, ?_, ?_⟩
  · intro w m
    exact (Finset.mem_insert.mp m).elim (fun e => e.le.trans dc) (AL _)
  intro F I v u f P Fix
  have fd : f d = d := Fix _ (I (Finset.mem_insert_self _ _)) le_rfl
  exact AT ((Finset.subset_insert _ _).trans I)
    ⟨P.mono, fun _ m h => Fix _ m h.le, P.bound, P.keep⟩ (.inl fd)

theorem ActiveLevel.to_blockThrough (H : ActiveLevel z₀ d c) :
    BlockThrough d d c c := by
  obtain ⟨A, AL, AT⟩ := H
  exact ⟨A, AL, fun _ I _ _ P fd _ => AT I P (.inl fd)⟩

/-- A sealed interval `ProtectedThrough d c t δ` together with its active-base
level test `ActiveLevel z₀ d c`. -/
structure ProtectedThroughAct (z₀ d c t δ : Ω) : Prop where
  through : ProtectedThrough d c t δ
  activeLevel : ActiveLevel z₀ d c

/-- Unified protection invariant on the half-open interval `[d, r)`,
subsuming `[d, d⁺)`, every sealed interval `[d, c⁺)`, and every accumulating
limit `[d, sup cᵢ)`. -/
structure ProtectedBelow (z₀ d r t δ : Ω) : Prop where
  low : d < r
  bound : r ≤ t
  closed : ∀ ⦃u w⦄, d < u → u < r → Reach u w → w < r
  level : ∀ ⦃x⦄, d ≤ x → x < r → ∃ c, x ≤ c ∧ c < r ∧ PrefixLevel d c
  activeLevel : ∀ ⦃x⦄, d ≤ x → x < r → ∃ c, x ≤ c ∧ c < r ∧ ActiveLevel z₀ d c
  stop : ∀ ⦃v j l⦄, d ≤ v → v < r → r ≤ j → (j < l ∨ (j = l ∧ ¬Step j)) → ChainStop d d v l
  fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → r ≤ y n →
    Marked (Response n x y E E) (y n) d d → i < n → d ≤ x i → x i < r → x i = y i

/-- Geometry for nonstep reach-children strictly above the protected boundary `r`. -/
def EarlierSourceGeometryFrom (z₀ d r j t κ : Ω) : Prop :=
  ∀ v, r ≤ v → v < j → ¬Step v → ∀ p, ChainActive z₀ d p → ReachParent p v →
    ∃ l, SourceGeometry z₀ d p v t κ l

/-- Source rows for active nonstep sources in `[r, j)`. -/
def RowsFrom (z₀ d r j t κ : Ω) : Prop :=
  ∀ u, r ≤ u → u < j → ¬Step u → AnyMotion z₀ d u → SourceRow z₀ d u t κ

theorem EarlierSourceGeometryFrom.mono {r j₁ j₂ : Ω} (H : EarlierSourceGeometryFrom z₀ d r j₂ t κ)
    (L : j₁ ≤ j₂) : EarlierSourceGeometryFrom z₀ d r j₁ t κ :=
  fun _ rv vj => H _ rv (vj.trans_le L)

theorem RowsFrom.mono {r j₁ j₂ : Ω} (H : RowsFrom z₀ d r j₂ t κ)
    (L : j₁ ≤ j₂) : RowsFrom z₀ d r j₁ t κ :=
  fun _ rv vj => H _ rv (vj.trans_le L)

theorem ProtectedBelow.of_base (U : QuietObstruction q d t δ) (K : d ⋖ r) :
    ProtectedBelow z₀ d r t δ where
  low := K.lt
  bound := le_of_not_gt (K.2 U.lt)
  closed := fun _ _ du ur _ => (du.not_ge (K.le_of_lt ur)).elim
  level := fun _ _ xr => ⟨d, K.le_of_lt xr, K.lt, PrefixLevel.base d⟩
  activeLevel := fun _ _ xr => ⟨d, K.le_of_lt xr, K.lt, ActiveLevel.base z₀ d⟩
  stop := fun _ _ _ dv vr _ _ => (le_antisymm (K.le_of_lt vr) dv) ▸ ChainStop.base d d _
  fixed := fun _ _ _ _ e _ _ Md s dx xr =>
    marked_finite e Md s.le ((le_antisymm (K.le_of_lt xr) dx) ▸ FiniteLayer.base d)

theorem ProtectedThroughAct.to_below (D : ProtectedThroughAct z₀ d c t δ) (K : c ⋖ r) :
    ProtectedBelow z₀ d r t δ where
  low := D.through.low.trans_lt K.lt
  bound := le_of_not_gt (K.2 D.through.high)
  closed := fun _ _ du ur R => (D.through.closed du (K.le_of_lt ur) R).trans_lt K.lt
  level := fun _ _ xr => ⟨c, K.le_of_lt xr, K.lt, D.through.level⟩
  activeLevel := fun _ _ xr => ⟨c, K.le_of_lt xr, K.lt, D.activeLevel⟩
  stop := fun _ _ l dv vr rj JL => by
    have rl : r < l := by
      rcases JL with jl | ⟨rfl, N⟩
      · exact rj.trans_lt jl
      · exact rj.lt_of_ne fun e => N ⟨c, e ▸ K⟩
    exact D.through.stop dv (K.le_of_lt vr) K.lt rl
  fixed := fun _ _ _ _ e V ry Md s dx xr =>
    D.through.fixed e V (K.lt.trans_le ry) Md s dx (K.le_of_lt xr)

theorem ProtectedBelow.of_limit
    (NE : ∃ r', r' < r ∧ ProtectedBelow z₀ d r' t δ)
    (Lim : ∀ x < r, ∃ r', x < r' ∧ r' < r ∧ ProtectedBelow z₀ d r' t δ)
    (B : r ≤ t) :
    ProtectedBelow z₀ d r t δ where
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
  activeLevel := fun _ dx xr => by
    obtain ⟨r', xr', r'r, P⟩ := Lim _ xr
    obtain ⟨c, xc, cr', L⟩ := P.activeLevel dx xr'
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

include hreg in
theorem ProtectedBelow.not_top (U : QuietObstruction q d t δ)
    (P : ProtectedBelow z₀ d t t δ) : False := by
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
theorem ProtectedBelow.strict (U : QuietObstruction q d t δ)
    (P : ProtectedBelow z₀ d r t δ) : r < t :=
  P.bound.lt_of_ne fun e => ProtectedBelow.not_top hreg U (e ▸ P)

theorem ProtectedBelow.source_above (P : ProtectedBelow z₀ d r t δ)
    (Rj : r ≤ j) (du : d < u) (R : Reach u j) : r ≤ u :=
  le_of_not_gt fun ur => Rj.not_gt (P.closed du ur R)

theorem ProtectedBelow.parent_above (P : ProtectedBelow z₀ d r t δ)
    (Rj : r ≤ j) (D : ChainActive z₀ d p) (A : ReachParent p j) :
    p = d ∨ r ≤ p :=
  D.low.eq_or_lt.elim (fun e => .inl e.symm) fun dp =>
    .inr (P.source_above Rj dp A.reach)

theorem ProtectedBelow.no_cofinal (P : ProtectedBelow z₀ d r t δ) :
    ¬ReachCofinal r r := by
  intro Q
  obtain ⟨u, du, ur, R⟩ := Q _ P.low
  exact (lt_irrefl r) (P.closed du ur R)

theorem ProtectedBelow.no_incoming (P : ProtectedBelow z₀ d r t δ) :
    ¬IncomingPin d r := by
  rintro ⟨b, Pin⟩
  exact (lt_irrefl r) (P.closed Pin.low Pin.lt Pin.reach)

include hreg in
theorem ProtectedBelow.parent_base (U : QuietObstruction q d t δ)
    (P : ProtectedBelow z₀ d r t δ) : ReachParent d r :=
  ⟨P.low, (U.limit.reach hreg U.lt.le).2.lower P.low.le P.bound,
    fun _ du ur R => (lt_irrefl r) (P.closed du ur R)⟩

theorem ProtectedBelow.later_move (P : ProtectedBelow z₀ d r t δ)
    (Rj : r ≤ j) (Cap : κ ≤ δ) (B : d ≤ p)
    (H : ActualMove z' d p j t κ n i x y) : r ≤ x i := by
  by_contra! xr
  exact H.move.ne (P.fixed H.row (H.bound.trans_le Cap) (Rj.trans H.roof)
    H.baseMarked H.index (B.trans H.parent) xr)

theorem ProtectedBelow.earlier_stop (P : ProtectedBelow z₀ d r t δ)
    (Rj : r ≤ j) (B : d ≤ p) (Pv : p ≤ v) (vr : v < r)
    (C' : j ≤ l) (N : j < l ∨ ¬Step j) : ChainStop d p v l := by
  have JL : j < l ∨ (j = l ∧ ¬Step j) := by
    rcases C'.eq_or_lt with rfl | jl
    · exact .inr ⟨rfl, N.resolve_left (lt_irrefl j)⟩
    · exact .inl jl
  obtain ⟨A, L, T⟩ := P.stop (B.trans Pv) vr Rj JL
  exact ⟨A, L, fun {_ _ _} I Q R => (T I Q R).trans B⟩

theorem ProtectedBelow.rows_before (P : ProtectedBelow z₀ d r t δ)
    (Rows : RowsFrom z₀ d r j t κ) (Ru : r ≤ u) (Uj : u ≤ j) :
    SourceRowsBefore z₀ d u t κ := by
  intro a au Ma R
  have ra := P.source_above Ru Ma.choose_spec.1 R
  exact Rows _ ra (au.trans_le Uj) (no_step_of_reach R au) Ma

theorem ProtectedBelow.repair (U : QuietObstruction q d t δ)
    (P : ProtectedBelow (o) d r t δ) (Ru : r ≤ u) (Uj : u < j)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l)
    (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ) (Rows : RowsFrom (o) d r j t κ) :
    WeakBandPlans (o) d d u k l c t κ :=
  repair_from_reaching_sources hreg U M K KL R T Lκ RS
    (P.rows_before Rows Ru Uj.le)

theorem ProtectedBelow.repair_standard (U : QuietObstruction q d t δ)
    (P : ProtectedBelow (o) d r t δ) (Ru : r ≤ u) (Uj : u < j)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l)
    (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ) (Rows : RowsFrom (o) d r j t κ) :
    RepairPlans (o) d u k l c t κ :=
  (P.repair hreg U Ru Uj M K KL R T Lκ RS Rows).standard

theorem ProtectedBelow.exists_max_of_family
    (S : Set Ω) (NE : S.Nonempty) (Sub : ∀ r ∈ S, ProtectedBelow (o) d r t δ) :
    ∃ r', ProtectedBelow (o) d r' t δ ∧ (∀ r ∈ S, r ≤ r') ∧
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
  have NE' : ∃ r < r', ProtectedBelow (o) d r t δ := by
    obtain ⟨r₀, hr₀⟩ := NE
    exact ⟨r₀, (hr' r₀ hr₀).lt_of_ne fun e => Mem (e ▸ hr₀), Sub _ hr₀⟩
  have NStep : ¬Step r' := by
    rintro ⟨w, K⟩
    obtain ⟨r, _, wr, rr'⟩ := Lim w K.lt
    exact K.2 wr rr'
  exact ⟨r', ProtectedBelow.of_limit NE' (fun x hx => by
    obtain ⟨r, hr, xr, rr'⟩ := Lim x hx
    exact ⟨r, xr, rr', Sub _ hr⟩) B, hr', .inr ⟨NStep, Lim⟩⟩

#print axioms ActiveLevel.to_prefixLevel
#print axioms ProtectedBelow.of_base
#print axioms ProtectedThroughAct.to_below
#print axioms ProtectedBelow.of_limit
#print axioms ProtectedBelow.not_top
#print axioms ProtectedBelow.repair
#print axioms ProtectedBelow.exists_max_of_family

end LogicUnity.CrossRepo.JointPinsClosure
