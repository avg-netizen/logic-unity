import LogicUnity.CrossRepo.JointPinsClosureSkipExtend

/-!
# Horizon blocking, inactive-limit sealing, and active-base exclusion past `ProtectedBelow`

At the maximal accumulating limit `r*` of `JointPinsClosure.gap_maximal_protected_limit`,
`ActiveLevel (o) d c₀` fails for every `c₀ ∈ [r*, a*)`, blocking direct application of
`long_pin_block_above` / `InteriorE_sealed_above`.

Here we prove six unconditional ZFC structural theorems advancing past that barrier:

1. **`blockThrough_of_protected_limit`**:
   At any protected boundary `PB : ProtectedBelow z₀ d r₀ t δ` with `Reach r₀ l` (`r₀ ≤ l`)
   and `∀ z > l, ¬ Age d r₀ z` (supplied at every nonstep limit `r₀ < t` by
   `ProtectedBelow.at_limit_geometry`), `BlockThrough d d r₀ l` holds unconditionally —
   requiring no `ActiveLevel` at or above `r₀`.
2. **`active_lowering_requires_unrowed_base`**:
   Even when `ChainActive (o) d (f d)` moves `d`, any `PosCopy` lowering `r₀` on the
   horizon test set must map `d` into `(d, r₀)` at a non-`SourceRow` image
   `d < f d < f r₀ < f l < r₀`.
3. **`long_pin_block_above_of_horizon_le` and `InteriorE_sealed_above_of_horizon_le_interior`**:
   Replacing `Act₀ : ActiveLevel (o) d c₀` by `BlockThrough d d r₀ l`, any first interior
   obstruction `InteriorE d a t δ` above `r₀` whose raw roof satisfies `l ≤ c` (in particular
   whenever `l ≤ a`, hence unconditionally whenever `¬ AnyMotion (o) d r₀`) seals into a full
   `SealedInterior d a w k c t` with `r₀ < a < w ⋖ k ⋖ c < t` and
   `ImmediateBetween (o) d r₀ c`.
4. **`SealedInterior.roof_blockThrough_from` and `SealedInterior.prefixLevel_from`**:
   Once `D : SealedInterior d a w k c t` is formed above `r₀` (`r₀ < a`, `RowsFrom (o) d r₀ a t δ`),
   both `BlockThrough d d c c` and `PrefixLevel d c` hold unconditionally from `D.test` and
   `D.immediate_from` — requiring **no** `ActiveLevel` at all.
5. **`no_active_base_in_sealed_cover` and `activeLevel_succ_of_sealed_cover`**:
   Whenever `(d, r₀)` is covered by intervals `[r', c']` each carrying
   `ImmediateBetween (o) d r' c'` and reach-closure
   `(∀ v z, d < v → v ≤ c' → Reach v z → z ≤ c')` (both satisfied by every `SealedInterior`
   without `ActiveLevel`), for any `D : SealedInterior d a w k c t` above `r₀` with
   `c ⋖ c_next ≤ t`:
   - the 8-point finite set `{o, d, a, p, w, k, c, c_next} ⊆ [0, c_next]` forces
     `f d = d ∨ r₀ ≤ f d` for every `PosCopy` with `ChainActive (o) d (f d)`; and
   - **`ActiveLevel (o) d c_next` holds unconditionally at the immediate successor `c_next`!**
6. **`gap_maximal_protected_limit_horizon`**:
   Refines `gap_maximal_protected_limit` with `BlockThrough d d r* l` and the sharp dichotomy
   between the sealed inactive-limit branch (`¬ AnyMotion (o) d r*`, giving `l < a*`,
   `BlockThrough d d l l`, `PrefixLevel d l`, `SealedInterior d a* w k c t`,
   `BlockThrough d d c c`, and `PrefixLevel d c`) and the plain active-limit branch
   (`AnyMotion (o) d r* ∧ ¬ ReachCofinal r* r* ∧ ¬ IncomingPin d r* ∧ RowGuard d r* t δ`).
-/

namespace LogicUnity.CrossRepo.JointPinsClosureLimitHorizon

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsCutPrefixLowering (replacePrefix)
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open LogicUnity.CrossRepo.JointPinsClosureClusterSite
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit (QuietObstruction)
open LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit
open LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryWindow
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlan
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanPinnedFix
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyLeastCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralRestore
  LogicUnity.CrossRepo.DotJointPinsReachLimitMovingWindow
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlainRows
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginOrder
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog
  LogicUnity.CrossRepo.DotJointPinsReachLimitRestoreOrigin
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanBuild
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighLanding
  LogicUnity.CrossRepo.DotJointPinsReachLimitInputGraphCover
  LogicUnity.CrossRepo.DotJointPinsReachLimitLandingPrefixRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitOutputHorizon
  LogicUnity.CrossRepo.DotJointPinsReachLimitCapParameter
  LogicUnity.CrossRepo.DotJointPinsReachLimitExactLandingAlternative
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighParentCopy
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryOriginCap
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitPivot
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail
  LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanFixed
  LogicUnity.CrossRepo.DotJointPinsReachLimitLocalOriginCap
  LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeStop
  LogicUnity.CrossRepo.DotJointPinsReachLimitIntegratedEFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInterior
  LogicUnity.CrossRepo.DotJointPinsReachLimitCoreReduction
  LogicUnity.CrossRepo.DotJointPinsReachLimitPathTrap
  LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalRankFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyInteriorTop
  LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin
  LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitMark
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginReset
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowInduction
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlain
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlainTail
  LogicUnity.CrossRepo.DotJointPinsReachLimitLeastCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitPacketKeep
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPacketKeep
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyEscape
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanBuild
  LogicUnity.CrossRepo.DotJointPinsReachLimitAllOriginFloor
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBasePlan
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalDirect
  LogicUnity.CrossRepo.DotJointPinsReachLimitOutgoingHorizon
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeneralRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitRows
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStopGeometry
  LogicUnity.CrossRepo.DotJointPinsReachLimitCapObstruction
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryStopFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitHeight
  LogicUnity.CrossRepo.DotJointPinsReachLimitParentHorizonTest
  LogicUnity.CrossRepo.DotJointPinsReachLimitLocalFixedStamp
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
  LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteHorizonCore
open LogicUnity.CrossRepo.JointPinsClosure

set_option linter.unusedSectionVars false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

section LimitHorizon

variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

include hreg in
/-- **Unconditional horizon `BlockThrough` at a protected limit**:
if `PB : ProtectedBelow z₀ d r₀ t δ`, `Reach r₀ l` (`r₀ ≤ l`), and `∀ z > l, ¬ Age d r₀ z`,
then `BlockThrough d d r₀ l` holds with test points bounded by `l`. -/
theorem blockThrough_of_protected_limit {z₀ d r₀ t δ l : Ω}
    (PB : ProtectedBelow z₀ d r₀ t δ) (Rrl : Reach r₀ l)
    (NoAge : ∀ z, l < z → ¬ Age d r₀ z) :
    BlockThrough d d r₀ l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rl : r₀ ≤ l := reach_le Rrl
  obtain ⟨b, K⟩ := exists_covBy_of_noMaxOrder l
  have hNo : ¬ Age d r₀ b := NoAge b K.lt
  have hShape : Shape 1 (cons d (fun _ => r₀)) (cons d (fun _ => b)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact PB.low
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact PB.low.trans (rl.trans_lt K.lt)
    · intro i hi
      interval_cases i
      exacts [le_rfl, rl.trans K.le]
  have hTest : ∃ B : Finset Ω, (∀ w ∈ B, w < b) ∧
      ¬ ∃ g, Response 1 (cons d (fun _ => r₀)) (cons d (fun _ => b)) E E B g := by
    by_contra h
    push Not at h
    exact hNo (unfold_E.mpr ⟨hShape, h⟩)
  obtain ⟨B, hBlow, hNoResp⟩ := hTest
  have hBle : ∀ w ∈ B, w ≤ l := fun w hw => K.le_of_lt (hBlow w hw)
  let T : Finset Ω := {d, r₀, l} ∪ B
  refine ⟨T, ?_, ?_⟩
  · intro z hz
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl) | hz
    exacts [PB.low.le.trans rl, rl, le_rfl, hBle z hz]
  intro F I s f P fd _
  by_contra! fr
  have dF : d ∈ F := I (by simp [T])
  have rF : r₀ ∈ F := I (by simp [T])
  have lF : l ∈ F := I (by simp [T])
  have IB : B ⊆ F := Finset.subset_union_right.trans I
  have df : d < f r₀ := fd.symm.trans_lt (P.mono d dF r₀ rF PB.low)
  have Rfl : Reach (f r₀) (f l) := P.keep 0 _ _ Rrl (fun _ _ => ⟨rF, lF⟩)
  have fl : f l < r₀ := PB.closed df fr Rfl
  refine hNoResp ⟨f,
    fun x hx y hy hxy => P.mono x (IB hx) y (IB hy) hxy,
    fun x hx hxd => P.fix x (IB hx) hxd, ?_, ?_,
    fun m u v hE inB => P.keep m u v hE fun j hj => ⟨IB (inB j hj).1, IB (inB j hj).2⟩⟩
  · intro i hi hyB
    interval_cases i
    · exact fd
    · exact (lt_irrefl b (hBlow b hyB)).elim
  · intro x hx
    change f x < r₀
    rcases (hBle x hx).eq_or_lt with rfl | hxl
    · exact fl
    · exact (P.mono x (IB hx) l lF hxl).trans fl

/-- Even when `f d` moves to an active point (`ChainActive (o) d (f d)`), any `PosCopy`
lowering `r₀` on the horizon test set must satisfy `d < f d < f r₀ < f l < r₀` with
`¬ SourceRow (o) d (f d) t δ`. -/
theorem active_lowering_requires_unrowed_base {q d r₀ t δ l : Ω}
    (U : QuietObstruction q d t δ) (PB : ProtectedBelow (o) d r₀ t δ)
    (Rrl : Reach r₀ l) (lt_bound : l ≤ t)
    (NoAge : ∀ z, l < z → ¬ Age d r₀ z) :
    ∃ T : Finset Ω, (∀ z ∈ T, z ≤ l) ∧
      ∀ ⦃F s f⦄, T ⊆ F → PosCopy s d F f → ChainActive (o) d (f d) → f r₀ < r₀ →
        d < f d ∧ f d < f r₀ ∧ f l < r₀ ∧ AnyMotion (o) d (f d) ∧
        ¬ SourceRow (o) d (f d) t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rl : r₀ ≤ l := reach_le Rrl
  obtain ⟨BT, hBT_le, hBT⟩ := blockThrough_of_protected_limit hreg PB Rrl NoAge
  let T : Finset Ω := {o, d, r₀, l} ∪ BT
  refine ⟨T, ?_, ?_⟩
  · intro z hz
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz
    exacts [botElem_le hreg l, PB.low.le.trans rl, rl, le_rfl, hBT_le z hz]
  intro F s f I P V fr
  have oT : o ∈ T := by simp [T]
  have dT : d ∈ T := by simp [T]
  have rT : r₀ ∈ T := by simp [T]
  have lT : l ∈ T := by simp [T]
  have dF : d ∈ F := I dT
  have rF : r₀ ∈ F := I rT
  have lF : l ∈ F := I lT
  have IBT : BT ⊆ T := Finset.subset_union_right
  rcases V with fd | Mfd
  · exact (fr.not_ge (hBT F (IBT.trans I) s f P fd fd.ge)).elim
  have dfd : d < f d := Mfd.choose_spec.1
  have fdr : f d < f r₀ := P.mono d dF r₀ rF PB.low
  have dfr : d < f r₀ := dfd.trans fdr
  have Rfl : Reach (f r₀) (f l) := P.keep 0 _ _ Rrl (fun _ _ => ⟨rF, lF⟩)
  have fl : f l < r₀ := PB.closed dfr fr Rfl
  refine ⟨dfd, fdr, fl, Mfd, fun hSR => ?_⟩
  have PT : PosCopy s d T f := P.restrict I
  have hTL : ∀ z ∈ T, z ≤ l := by
    intro z hz
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz
    exacts [botElem_le hreg l, PB.low.le.trans rl, rl, le_rfl, hBT_le z hz]
  have hFL : ∀ z ∈ T, f z ≤ l := fun z hz =>
    ((hTL z hz).eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun hzl => (PT.mono z hz l lT hzl).le)).trans (fl.le.trans rl)
  have Top_dl : Reach d l :=
    (U.limit.reach hreg U.lt.le).2.lower (PB.low.le.trans rl) lt_bound
  have Norm : PosCopy s d T (restoreThrough d f) :=
    local_normalize_stop_base hreg U (lt_bound.trans_lt U.base.bound) Top_dl lt_bound
      PT oT dT hTL hFL Mfd hSR
  have fd' : restoreThrough d f d = d := if_pos le_rfl
  have fr' : restoreThrough d f r₀ = f r₀ := if_neg PB.low.not_ge
  have hge := hBT T IBT s (restoreThrough d f) Norm fd' fd'.ge
  rw [fr'] at hge
  exact fr.not_ge hge

/-- **`long_pin_block_above` without `ActiveLevel`**:
any `BlockThrough d d r₀ l` with `l ≤ c` (supplied unconditionally at nonstep limits by
`blockThrough_of_protected_limit`) blocks `a > r₀` across a long pin `DirectPin a w c`. -/
theorem long_pin_block_above_of_horizon_le {q d r₀ l a w k c t δ : Ω}
    (U : QuietObstruction q d t δ) (Ra : r₀ < a) (M : AnyMotion (o) d a)
    (BTr : BlockThrough d d r₀ l) (hlc : l ≤ c)
    (Rows : RowsFrom (o) d r₀ a t δ)
    (P : DirectPin a w c) (R : Reach a c) (AW : a < w) (WK : w < k) (KC : k < c)
    (T : c ≤ t) : BlockThrough d d a c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, G⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨A₀, A₀L, A₀T⟩ := BTr
  have da := M.choose_spec.1
  have WC := WK.trans KC
  have AC := AW.trans WC
  have PC := le_of_not_gt (G.2 AC)
  have Z := QuietObstruction.direct hreg U (M.choose_spec.trim G) (PC.trans T)
  refine ⟨{d, r₀, a, p, w, k, c} ∪ A₀, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [(da.trans AC).le, (Ra.trans AC).le, AC.le, PC, WC.le, KC.le, le_rfl,
      (A₀L z m).trans hlc]
  intro F I s f D fd _
  have dF : d ∈ F := I (by simp)
  have rF : r₀ ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  by_contra! fa
  have fr₀ : r₀ ≤ f r₀ := A₀T F (Finset.subset_union_right.trans I) s f D fd fd.ge
  have rfa : r₀ ≤ f a := (fr₀.trans_lt (D.mono r₀ rF a aF Ra)).le
  have A := Z.map D dF aF pF
  rw [fd] at A
  have df := fd.symm.trans_lt (D.mono d dF a aF da)
  have U' : AnyMotion (o) d (f a) :=
    ⟨_, A.motion ((botElem_le hreg _).trans_lt U.limit.1) df⟩
  have X := P.map D aF wF cF
  have L := D.mono a aF w wF AW
  have Y : Reach (f a) (f c) := D.keep _ _ _ R (fun _ _ => ⟨aF, cF⟩)
  have V : f c ≤ t := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans df).le (fa.le.trans (AC.le.trans T))) Y)
  have I' := source_row_forces_pin_step hreg U X df.le L V
    (Rows _ rfa fa (no_step_of_reach X.reach L) U')
  exact I'.2 (D.mono w wF k kF WK) (D.mono k kF c cF KC)

/-- Helper turning `BlockThrough d d j j` (`d ≤ j`) into `PrefixLevel d j`. -/
theorem blockThrough_self_to_prefixLevel {d j : Ω} (dj : d ≤ j) (B : BlockThrough d d j j) :
    PrefixLevel d j := by
  classical
  obtain ⟨A, AL, AT⟩ := B
  refine ⟨insert d A, ?_, ?_⟩
  · intro z hz
    exact (Finset.mem_insert.mp hz).elim (fun e => e.le.trans dj) (AL z)
  intro F I v u f P Fix
  have fd : f d = d := Fix d (I (Finset.mem_insert_self d A)) le_rfl
  have Pd : PosCopy v d F f :=
    ⟨P.mono, fun z hz hzd => Fix z hz hzd.le, P.bound, P.keep⟩
  exact AT F ((Finset.subset_insert d A).trans I) v f Pd fd fd.ge

/-- **Roof `BlockThrough` without `ActiveLevel`**:
once `D : SealedInterior d a w k c t` holds above `r₀` (`r₀ < a`, `RowsFrom (o) d r₀ a t δ`),
`BlockThrough d d c c` follows unconditionally from `D.test` and `D.immediate_from`. -/
theorem roof_blockThrough_from {q d r₀ a w k c t δ : Ω}
    (U : QuietObstruction q d t δ) (Ra : r₀ < a) (M : AnyMotion (o) d a)
    (D : SealedInterior d a w k c t) (Rows : RowsFrom (o) d r₀ a t δ) :
    BlockThrough d d c c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Imm : ImmediateBetween (o) d r₀ c := D.immediate_from hreg U Ra Rows
  obtain ⟨p, Ga⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨BT, BTL, BTT⟩ := D.test
  have da : d < a := M.choose_spec.1
  have od : o < d := (botElem_le hreg _).trans_lt U.limit.1
  have ac : a < c := D.pinLt.trans (D.first.lt.trans D.second.lt)
  have pc : p ≤ c := le_of_not_gt (Ga.2 ac)
  have Dir_da : DirectPin d a p :=
    QuietObstruction.direct hreg U (M.choose_spec.trim Ga) (pc.trans D.bound)
  let T : Finset Ω := {o, d, a, p, w, k, c} ∪ BT
  refine ⟨T, ?_, ?_⟩
  · intro z hz
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hz
    exacts [botElem_le hreg c, (da.trans ac).le, ac.le, pc,
      (D.first.lt.trans D.second.lt).le, D.second.le, le_rfl, BTL z hz]
  intro F I s f P fd _
  by_contra! fc_lt
  have fa_ge : a ≤ f a := BTT F (Finset.subset_union_right.trans I) s f P fd fd.ge
  have r_fa : r₀ ≤ f a := Ra.le.trans fa_ge
  have dF : d ∈ F := I (by simp [T])
  have aF : a ∈ F := I (by simp [T])
  have pF : p ∈ F := I (by simp [T])
  have wF : w ∈ F := I (by simp [T])
  have kF : k ∈ F := I (by simp [T])
  have cF : c ∈ F := I (by simp [T])
  have Dir_map : DirectPin (f d) (f a) (f p) := Dir_da.map P dF aF pF
  rw [fd] at Dir_map
  have df_a : d < f a := da.trans_le fa_ge
  have M_fa : AnyMotion (o) d (f a) := ⟨_, Dir_map.motion od df_a⟩
  have R_a_w : Reach a w := D.reach.lower D.pinLt.le (D.first.lt.trans D.second.lt).le
  have R_fa_fw : Reach (f a) (f w) := P.keep 0 _ _ R_a_w (fun _ _ => ⟨aF, wF⟩)
  have fw_lt : f a < f w := P.mono a aF w wF D.pinLt
  have Mot_fa : Motion (o) (f c) (f a) (f w) :=
    (D.longPin.map P aF wF cF).motion (od.trans df_a) fw_lt
  have hStep : f w ⋖ f c := Imm r_fa M_fa R_fa_fw Mot_fa fc_lt
  exact hStep.2 (P.mono w wF k kF D.first.lt) (P.mono k kF c cF D.second.lt)

/-- **Roof `PrefixLevel` without `ActiveLevel`**. -/
theorem roof_prefixLevel_from {q d r₀ a w k c t δ : Ω}
    (U : QuietObstruction q d t δ) (Ra : r₀ < a) (M : AnyMotion (o) d a)
    (D : SealedInterior d a w k c t) (Rows : RowsFrom (o) d r₀ a t δ) :
    PrefixLevel d c :=
  blockThrough_self_to_prefixLevel (D.low.le.trans (reach_le D.reach))
    (roof_blockThrough_from hreg U Ra M D Rows)

/-- **`InteriorE_sealed_above` without `ActiveLevel` whenever `l ≤ a` (e.g. inactive limits)**:
seals `InteriorE d a t δ` into `SealedInterior d a w k c t` with `c < t`,
`ImmediateBetween (o) d r₀ c`, `BlockThrough d d c c`, and `PrefixLevel d c`. -/
theorem InteriorE_sealed_above_of_horizon_le_interior {q d r₀ l a t δ : Ω}
    (U : QuietObstruction q d t δ) (PB : ProtectedBelow (o) d r₀ t δ)
    (Rrl : Reach r₀ l) (NoAge : ∀ z, l < z → ¬ Age d r₀ z)
    (Ra : r₀ < a) (hla : l ≤ a) (M : AnyMotion (o) d a)
    (I : InteriorE d a t δ) (Rows : RowsFrom (o) d r₀ a t δ) :
    ∃ w k c, SealedInterior d a w k c t ∧ c < t ∧ ImmediateBetween (o) d r₀ c ∧
      BlockThrough d d c c ∧ PrefixLevel d c := by
  obtain ⟨n, x, y, i, w, k, e, s, R, Y, V, AW, WY, K, KY, P, Ka, Md, Marks, Wm, First⟩ := I.witness
  obtain ⟨H, Pin, Ra', T⟩ := skip_interior_roof_exact hreg U M I.reachLimit I.origins
    (PB.rows_before Rows Ra.le le_rfl) e V s R Y AW WY K KY P Ka Md Marks Wm First
  have hlc : l ≤ y n := hla.trans (AW.trans (K.lt.trans H.lt)).le
  have BTr : BlockThrough d d r₀ l := blockThrough_of_protected_limit hreg PB Rrl NoAge
  have D : SealedInterior d a w k (y n) t :=
    ⟨M.choose_spec.1, AW, K, H, P, Pin, Ra', T,
      long_pin_block_above_of_horizon_le hreg U Ra M BTr hlc Rows Pin Ra' AW K.lt H.lt T,
      I.origins⟩
  exact ⟨w, k, y n, D, D.strict hreg U M, D.immediate_from hreg U Ra Rows,
    roof_blockThrough_from hreg U Ra M D Rows,
    roof_prefixLevel_from hreg U Ra M D Rows⟩

/-- **Full unconditional package at any inactive nonstep protected limit `r₀`**:
without `ActiveLevel (o) d r₀`, we still obtain `BlockThrough d d l l`, `PrefixLevel d l`,
`l < a`, and a full `SealedInterior d a w k c t` (`c < t`, `ImmediateBetween (o) d r₀ c`,
`BlockThrough d d c c`, `PrefixLevel d c`) at the first interior obstruction `a > r₀`. -/
theorem inactive_protected_limit_horizon_package {q d r₀ t δ l a : Ω}
    (U : QuietObstruction q d t δ) (PB : ProtectedBelow (o) d r₀ t δ)
    (G : SourceGeometry (o) d d r₀ t δ l)
    (NoAge : ∀ z, l < z → ¬ Age d r₀ z)
    (NAct : ¬ AnyMotion (o) d r₀)
    (Ra : r₀ < a) (M : AnyMotion (o) d a)
    (I : InteriorE d a t δ) (Rows : RowsFrom (o) d r₀ a t δ) :
    l < a ∧
    BlockThrough d d r₀ l ∧
    BlockThrough d d l l ∧
    PrefixLevel d l ∧
    ∃ w k c, SealedInterior d a w k c t ∧ c < t ∧ ImmediateBetween (o) d r₀ c ∧
      BlockThrough d d c c ∧ PrefixLevel d c := by
  have la : l < a := PB.inactive_limit_interior_above_horizon hreg NAct G.top Ra M
  have BTr : BlockThrough d d r₀ l := blockThrough_of_protected_limit hreg PB G.top.1 NoAge
  have Rel : RelativeBlock r₀ l l := SourceGeometry.relative hreg U G le_rfl NAct
  have BTl : BlockThrough d d l l := Rel.after BTr
  have PLl : PrefixLevel d l :=
    blockThrough_self_to_prefixLevel (PB.low.le.trans (reach_le G.top.1)) BTl
  obtain ⟨w, k, c, D, ct, Imm, BTc, PLc⟩ :=
    InteriorE_sealed_above_of_horizon_le_interior hreg U PB G.top.1 NoAge Ra la.le M I Rows
  exact ⟨la, BTr, BTl, PLl, w, k, c, D, ct, Imm, BTc, PLc⟩

/-- **8-point active-base exclusion across any cover by sealed intervals**:
if every point `u ∈ (d, r₀)` lies in an interval `[r', c']` carrying
`ImmediateBetween (o) d r' c'` and reach-closure `(∀ v z, d < v → v ≤ c' → Reach v z → z ≤ c')`
(both satisfied by every `SealedInterior`), then for any sealed interior
`D : SealedInterior d a w k c t` above `r₀` (`r₀ ≤ a`) with `c ⋖ c_next` (`c_next ≤ t`),
there is a finite 8-point set `F₀ ⊆ [0, c_next]` such that every `PosCopy` on `F ⊇ F₀` with
`ChainActive (o) d (f d)` satisfies `f d = d ∨ r₀ ≤ f d`. -/
theorem no_active_base_in_sealed_cover {q d r₀ a w k c c_next t δ : Ω}
    (U : QuietObstruction q d t δ)
    (Cover : ∀ u, d < u → u < r₀ →
      ∃ r' c', r' ≤ u ∧ u ≤ c' ∧ ImmediateBetween (o) d r' c' ∧
        ∀ ⦃v z⦄, d < v → v ≤ c' → Reach v z → z ≤ c')
    (Ra : r₀ ≤ a) (M : AnyMotion (o) d a) (D : SealedInterior d a w k c t)
    (Knext : c ⋖ c_next) (hnext_t : c_next ≤ t) :
    ∃ F₀ : Finset Ω, (∀ z ∈ F₀, z ≤ c_next) ∧
      ∀ ⦃F s f⦄, F₀ ⊆ F → PosCopy s d F f → ChainActive (o) d (f d) →
        f d = d ∨ r₀ ≤ f d := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, Ga⟩ := exists_covBy_of_noMaxOrder a
  have da : d < a := M.choose_spec.1
  have od : o < d := (botElem_le hreg _).trans_lt U.limit.1
  have ac : a < c := D.pinLt.trans (D.first.lt.trans D.second.lt)
  have pc : p ≤ c := le_of_not_gt (Ga.2 ac)
  have Dir_da : DirectPin d a p :=
    QuietObstruction.direct hreg U (M.choose_spec.trim Ga) (pc.trans D.bound)
  let F₀ : Finset Ω := {o, d, a, p, w, k, c, c_next}
  refine ⟨F₀, ?_, ?_⟩
  · intro z hz
    simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [botElem_le hreg c_next,
      (da.trans (ac.trans Knext.lt)).le,
      (ac.trans Knext.lt).le,
      pc.trans Knext.le,
      (D.first.lt.trans (D.second.lt.trans Knext.lt)).le,
      (D.second.lt.trans Knext.lt).le,
      Knext.le,
      le_rfl]
  intro F s f I P V
  rcases V with fd | Mfd
  · exact .inl fd
  refine .inr (le_of_not_gt fun fdr => ?_)
  have dfd : d < f d := Mfd.choose_spec.1
  obtain ⟨r', c', r_fd, fd_c', Imm, Closed⟩ := Cover (f d) dfd fdr
  have dF : d ∈ F := I (by simp [F₀])
  have aF : a ∈ F := I (by simp [F₀])
  have pF : p ∈ F := I (by simp [F₀])
  have wF : w ∈ F := I (by simp [F₀])
  have kF : k ∈ F := I (by simp [F₀])
  have cF : c ∈ F := I (by simp [F₀])
  have cnF : c_next ∈ F := I (by simp [F₀])
  have R_d_cn : Reach d c_next :=
    (U.limit.reach hreg U.lt.le).2.lower (da.trans (ac.trans Knext.lt)).le hnext_t
  have R_fd_fcn : Reach (f d) (f c_next) := P.keep 0 _ _ R_d_cn (fun _ _ => ⟨dF, cnF⟩)
  have fcn_le : f c_next ≤ c' := Closed dfd fd_c' R_fd_fcn
  have fc_lt : f c < c' := (P.mono c cF c_next cnF Knext.lt).trans_le fcn_le
  have fd_fa : f d < f a := P.mono d dF a aF da
  have r_fa : r' ≤ f a := r_fd.trans fd_fa.le
  have M_fa : AnyMotion (o) d (f a) := (Dir_da.map P dF aF pF).active hreg Mfd fd_fa
  have R_a_w : Reach a w := D.reach.lower D.pinLt.le (D.first.lt.trans D.second.lt).le
  have R_fa_fw : Reach (f a) (f w) := P.keep 0 _ _ R_a_w (fun _ _ => ⟨aF, wF⟩)
  have fw_lt : f a < f w := P.mono a aF w wF D.pinLt
  have o_fa : o < f a := od.trans (dfd.trans fd_fa)
  have Mot_fa : Motion (o) (f c) (f a) (f w) :=
    (D.longPin.map P aF wF cF).motion o_fa fw_lt
  have hStep : f w ⋖ f c := Imm r_fa M_fa R_fa_fw Mot_fa fc_lt
  exact hStep.2 (P.mono w wF k kF D.first.lt) (P.mono k kF c cF D.second.lt)

/-- **`ActiveLevel (o) d c_next` at the immediate successor `c ⋖ c_next` across a sealed cover**:
even without `ActiveLevel (o) d c`, a `SealedInterior d a w k c t` above a sealed cover of
`(d, r₀)` unconditionally yields `ActiveLevel (o) d c_next`! -/
theorem activeLevel_succ_of_sealed_cover {q d r₀ a w k c c_next t δ : Ω}
    (U : QuietObstruction q d t δ)
    (Cover : ∀ u, d < u → u < r₀ →
      ∃ r' c', r' ≤ u ∧ u ≤ c' ∧ ImmediateBetween (o) d r' c' ∧
        ∀ ⦃v z⦄, d < v → v ≤ c' → Reach v z → z ≤ c')
    (Ra : r₀ < a) (M : AnyMotion (o) d a) (D : SealedInterior d a w k c t)
    (Rows : RowsFrom (o) d r₀ a t δ)
    (Knext : c ⋖ c_next) (hnext_t : c_next ≤ t) :
    ActiveLevel (o) d c_next := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨F₀, hF₀, hNoMid⟩ :=
    no_active_base_in_sealed_cover hreg U Cover Ra.le M D Knext hnext_t
  obtain ⟨BTc, hBTc_le, hBTc⟩ := roof_blockThrough_from hreg U Ra M D Rows
  have Imm : ImmediateBetween (o) d r₀ c := D.immediate_from hreg U Ra Rows
  obtain ⟨p, Ga⟩ := exists_covBy_of_noMaxOrder a
  have da : d < a := M.choose_spec.1
  have od : o < d := (botElem_le hreg _).trans_lt U.limit.1
  have ac : a < c := D.pinLt.trans (D.first.lt.trans D.second.lt)
  have pc : p ≤ c := le_of_not_gt (Ga.2 ac)
  have Dir_da : DirectPin d a p :=
    QuietObstruction.direct hreg U (M.choose_spec.trim Ga) (pc.trans D.bound)
  let A : Finset Ω := {o, d, a, p, w, k, c, c_next} ∪ (F₀ ∪ BTc)
  refine ⟨A, ?_, ?_⟩
  · intro z hz
    simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hz | hz
    exacts [botElem_le hreg c_next,
      (da.trans (ac.trans Knext.lt)).le,
      (ac.trans Knext.lt).le,
      pc.trans Knext.le,
      (D.first.lt.trans (D.second.lt.trans Knext.lt)).le,
      (D.second.lt.trans Knext.lt).le,
      Knext.le,
      le_rfl,
      hF₀ z hz,
      (hBTc_le z hz).trans Knext.le]
  intro F s f I P V
  by_contra! fcn_lt
  have cF : c ∈ F := I (by simp [A])
  have cnF : c_next ∈ F := I (by simp [A])
  have fcn_le : f c_next ≤ c := Knext.le_of_lt fcn_lt
  have fc_lt : f c < c := (P.mono c cF c_next cnF Knext.lt).trans_le fcn_le
  have IF₀ : F₀ ⊆ F := (Finset.subset_union_left.trans Finset.subset_union_right).trans I
  have IBTc : BTc ⊆ F := (Finset.subset_union_right.trans Finset.subset_union_right).trans I
  rcases V with fd | Mfd
  · exact fc_lt.not_ge (hBTc F IBTc s f P fd fd.ge)
  have r_fd : r₀ ≤ f d :=
    (hNoMid IF₀ P (.inr Mfd)).resolve_left Mfd.choose_spec.1.ne'
  have dF : d ∈ F := I (by simp [A])
  have aF : a ∈ F := I (by simp [A])
  have pF : p ∈ F := I (by simp [A])
  have wF : w ∈ F := I (by simp [A])
  have kF : k ∈ F := I (by simp [A])
  have fd_fa : f d < f a := P.mono d dF a aF da
  have r_fa : r₀ ≤ f a := r_fd.trans fd_fa.le
  have M_fa : AnyMotion (o) d (f a) := (Dir_da.map P dF aF pF).active hreg Mfd fd_fa
  have R_a_w : Reach a w := D.reach.lower D.pinLt.le (D.first.lt.trans D.second.lt).le
  have R_fa_fw : Reach (f a) (f w) := P.keep 0 _ _ R_a_w (fun _ _ => ⟨aF, wF⟩)
  have fw_lt : f a < f w := P.mono a aF w wF D.pinLt
  have o_fa : o < f a := od.trans (Mfd.choose_spec.1.trans fd_fa)
  have Mot_fa : Motion (o) (f c) (f a) (f w) :=
    (D.longPin.map P aF wF cF).motion o_fa fw_lt
  have hStep : f w ⋖ f c := Imm r_fa M_fa R_fa_fw Mot_fa fc_lt
  exact hStep.2 (P.mono w wF k kF D.first.lt) (P.mono k kF c cF D.second.lt)

/-- **Refined maximal-limit dichotomy in any strict gap `S_E < C_E`**:
at the maximal accumulating limit `r_star` of `gap_maximal_protected_limit`,
`BlockThrough d d r_star l` holds unconditionally, and either:
- `¬ AnyMotion (o) d r_star`, in which case `l < a_star`, `BlockThrough d d l l`,
  `PrefixLevel d l`, and `a_star` seals unconditionally into a `SealedInterior` above `l`
  with `BlockThrough d d c c` and `PrefixLevel d c`; or
- `AnyMotion (o) d r_star` holds at `r_star` (with `¬ ReachCofinal r_star r_star`,
  `¬ IncomingPin d r_star`, and `RowGuard d r_star t δ`). -/
theorem gap_maximal_protected_limit_horizon (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r_star l a_star,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      d < r_star ∧ r_star < a_star ∧ a_star < t ∧ ¬ Step r_star ∧
      ProtectedBelow (o) d r_star t δ ∧
      SourceGeometry (o) d d r_star t δ l ∧
      BlockThrough d d r_star l ∧
      ((¬ AnyMotion (o) d r_star ∧ l < a_star ∧ BlockThrough d d l l ∧ PrefixLevel d l ∧
          ∃ w k c, SealedInterior d a_star w k c t ∧ c < t ∧ ImmediateBetween (o) d r_star c ∧
            BlockThrough d d c c ∧ PrefixLevel d c) ∨
       (AnyMotion (o) d r_star ∧ ¬ ReachCofinal r_star r_star ∧ ¬ IncomingPin d r_star ∧
          RowGuard d r_star t δ)) := by
  obtain ⟨q, d, t, δ, r_star, l, a_star, hδ, J, U, _, _, dr, rt, NStep, PB, _, _, _, G, NoAge,
    _, ra, at', Ma, Int, _, Rows, _⟩ := gap_maximal_protected_limit hreg Gap
  have BTr : BlockThrough d d r_star l := blockThrough_of_protected_limit hreg PB G.top.1 NoAge
  by_cases Mr : AnyMotion (o) d r_star
  · exact ⟨q, d, t, δ, r_star, l, a_star, hδ, J, U, dr, ra, at', NStep, PB, G, BTr,
      .inr ⟨Mr, PB.no_cofinal, PB.no_incoming, G.row.plain hreg PB.no_incoming PB.no_cofinal⟩⟩
  · obtain ⟨la, _, BTl, PLl, w, k, c, D, ct, Imm, BTc, PLc⟩ :=
      inactive_protected_limit_horizon_package hreg U PB G NoAge Mr ra Ma Int Rows
    exact ⟨q, d, t, δ, r_star, l, a_star, hδ, J, U, dr, ra, at', NStep, PB, G, BTr,
      .inl ⟨Mr, la, BTl, PLl, w, k, c, D, ct, Imm, BTc, PLc⟩⟩

end LimitHorizon

end LogicUnity.CrossRepo.JointPinsClosureLimitHorizon

#print axioms LogicUnity.CrossRepo.JointPinsClosureLimitHorizon.blockThrough_of_protected_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosureLimitHorizon.active_lowering_requires_unrowed_base
#print axioms LogicUnity.CrossRepo.JointPinsClosureLimitHorizon.long_pin_block_above_of_horizon_le
#print axioms LogicUnity.CrossRepo.JointPinsClosureLimitHorizon.roof_blockThrough_from
#print axioms LogicUnity.CrossRepo.JointPinsClosureLimitHorizon.roof_prefixLevel_from
#print axioms LogicUnity.CrossRepo.JointPinsClosureLimitHorizon.InteriorE_sealed_above_of_horizon_le_interior
#print axioms LogicUnity.CrossRepo.JointPinsClosureLimitHorizon.inactive_protected_limit_horizon_package
#print axioms LogicUnity.CrossRepo.JointPinsClosureLimitHorizon.no_active_base_in_sealed_cover
#print axioms LogicUnity.CrossRepo.JointPinsClosureLimitHorizon.activeLevel_succ_of_sealed_cover
#print axioms LogicUnity.CrossRepo.JointPinsClosureLimitHorizon.gap_maximal_protected_limit_horizon
