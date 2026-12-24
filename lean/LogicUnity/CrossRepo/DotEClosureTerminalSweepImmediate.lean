import LogicUnity.CrossRepo.DotEClosureTerminalSweepReady

namespace LogicUnity.CrossRepo.DotEClosureTerminalSweep

open JointPinsClosure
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

open GeminiEClosureHorizon JointPinsClosureTerminalPin DotEClosureTerminalGuard

variable (B₀ : FarRoof (botElem hreg) d r a w k c l t δ)
variable (Lay : LayerEnd c j)
include hreg B₀ Lay

/-- Immediacy can be propagated from a swept cut to a compressed
motion whose output is above the cut but whose origin may be below
it. Earlier sealed pieces cannot reach the new cut; gap sources
have global fixedness; between r and j only r can reach across. -/
theorem swept_motion_immediate (U : QuietObstruction q d t δ)
    (H : SweptPrefix d t δ j r₀) (jr : j≤r₀)
    (I : ImmediateBetween (o) d r₀ κ)
    {s z h : Ω} (rz : r₀≤z) (M : AnyMotion (o) d s) (R : Reach s z)
    (N : Motion (o) h s z) (hk : h<κ) (ht : h≤t) : z⋖h := by
  have ds := M.choose_spec.1
  have zt := N.hi.le.trans ht
  have V := ht.trans_lt U.base.bound
  rcases le_or_gt r₀ s with rs|sr
  · exact I rs M R N hk
  have unmarked (NM : ¬Marked (Response 2 (triple (o) s h) (triple (o) z h) E E) h d d) : z⋖h :=
    U.immediate hreg (QuietObstruction.exceptional hreg U N.2 V
      (by decide : 1<2) (ds.trans N.1).le zt NM).motion
  rcases le_or_gt j s with js|sj
  · rcases H s js sr with ⟨p',c',ps,sc,cr,S⟩|⟨_,_,G⟩
    · have Rps : Reach p' s := (show Reach p' c' from S.top.1).lower ps sc
      exact (cr.not_ge (rz.trans (S.top.2 (reach_trans Rps R)))).elim
    by_cases Md : Marked (Response 2 (triple (o) s h) (triple (o) z h) E E) h d d
    · exact (N.1.ne (G N.2 V Md (i:=1) (by decide) rfl)).elim
    exact unmarked Md
  have rj : r<j := B₀.roof.above.trans (B₀.roof.roof_lt.trans Lay.lt)
  have rs : r≤s := B₀.below.source_above (rj.le.trans (jr.trans rz)) ds R
  rcases rs.eq_or_lt with rfl|rs
  · by_cases Md : Marked (Response 2 (triple (o) r h) (triple (o) z h) E E) h d d
    · exact (N.1.ne (((B₀.guard hreg) N.2 V (i:=1) (by decide) N.1.le zt R Md).2
        1 (by decide) le_rfl)).elim
    exact unmarked Md
  rcases le_or_gt s c with sc|cs
  · have S := B₀.roof.local_seal hreg U B₀.below.low
    exact ((Lay.lt.trans_le (jr.trans rz)).not_ge (S.test.isolates S.low S.reach rs sc R)).elim
  have Fs := (Lay.all _ sj).resolve_left cs.not_gt
  exact (no_step_of_reach R N.1 (step_of_finiteLayer_lt Fs cs)).elim

variable {j_cut : Ω}
theorem swept_immediate_first (U : QuietObstruction q d t δ)
    (H₀ : SweptPrefix d t δ j r₀) (jr : j≤r₀) (L : ImmediateBetween (o) d r₀ κ)
    (Rp : r₀ ≤ p) (M : AnyMotion (o) d p) (e : E n x y) (V : y n < κ) (B : y n ≤ t)
    (s : i < n) (R : Reach p (y i)) (X : p ≤ x i)
    (Md : Marked (Response n x y E E) (y n) d d)
    (pv : p < v) (vl : v ≤ y i)
    (W : Marked (Response n x y E E) (y n) p v)
    (Min : ∀ z, p ≤ z → z < v → ¬Marked (Response n x y E E) (y n) p z)
    (K : v ⋖ j_cut) (Room : j_cut ≤ y i ∨ x i < y i ∨ Reach p j_cut) : y n ≤ j_cut := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra! J
  obtain ⟨l, H⟩ := exists_covBy_of_noMaxOrder j_cut
  have dp := M.choose_spec.1
  have od := (botElem_le hreg _).trans_lt U.limit.1
  have op := od.trans dp
  have Y := e.shape.right _ _ s le_rfl
  have D := row_system hreg e s op (R.lower X (e.shape.le _ s.le))
  have N := D.rise pv vl W Min K
  have Act := moves_chain hreg M ⟨_, N⟩
  obtain ⟨b, P⟩ := exists_covBy_of_noMaxOrder p
  have vb := le_of_not_gt (P.2 pv)
  have bv := vb.lt_of_ne fun h => QuietObstruction.safe_succ hreg U M (h ▸ P)
    (vl.trans (Y.le.trans B)) Act
  have lc := (le_of_not_gt (H.2 J)).trans_lt V
  refine (L Rp M (R.lower pv.le vl) (motion_of_tight_pairs hreg K H pv op ?_) lc).2 K.lt H.lt
  intro F LF
  obtain ⟨A, AL, AT⟩ := Md
  obtain ⟨S', SL, ST⟩ := W
  let T := {o, d, p, v, j_cut, y i} ∪ (A ∪ (S' ∪ F))
  obtain ⟨G, f, Q, I, Low⟩ := D.compress_to pv vl Min (F := T) (by
    intro z h
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | h | h | h
    exacts [op.trans (pv.trans (K.lt.trans J)), dp.trans (pv.trans (K.lt.trans J)),
      pv.trans (K.lt.trans J), K.lt.trans J, J, Y, AL _ h, SL _ h, (LF _ h).trans_lt J])
  have oG : o ∈ G := I (by simp [T])
  have dG : d ∈ G := I (by simp [T])
  have pG : p ∈ G := I (by simp [T])
  have vG : v ∈ G := I (by simp [T])
  have jG : j_cut ∈ G := I (by simp [T])
  have yG : y i ∈ G := I (by simp [T])
  have P' := D.copy _ _ Q
  have fo := D.start _ _ Q oG
  have Z := N.map P' oG pG vG jG
  rw [fo] at Z
  have fd := AT _ _ Q (fun _ h => I (by simp [T, h]))
  have df := fd.trans_lt (P'.mono _ dG _ pG dp)
  have fv := ST _ _ Q (fun _ h => I (by simp [T, h]))
  have fp := Low _ (by simp [T]) pv
  have RF : Reach (f p) (f v) := P'.keep _ _ _ (R.lower pv.le vl) (fun _ _ => ⟨pG, vG⟩)
  have Mf := (ChainActive.before hreg (.inr M) (RF.lower fp.le fv) df.le).resolve_left df.ne'
  have Mv := moves_chain hreg Mf ⟨_, Z⟩
  have fc := (P'.bound _ jG).trans_le (e.shape.le _ le_rfl)
  have Step' := swept_motion_immediate hreg B₀ Lay U H₀ jr L (Rp.trans fv) Mf RF Z (fc.trans V) (fc.le.trans B)
  have X' := Q.pin _ s.le yG
  have fv' := (vl.eq_or_lt.elim (fun h => (congrArg f h).le)
    (fun h => (P'.mono _ vG _ yG h).le)).trans_eq X'
  have PJ := fv.trans Step'.le
  have R' : Reach p (f j_cut) := by
    rcases Room with h | h | h
    · exact R.lower PJ (((h.eq_or_lt.elim (fun h => (congrArg f h).le)
        (fun h => (P'.mono _ jG _ yG h).le)).trans_eq X').trans (e.shape.le _ s.le))
    · exact R.lower PJ (le_of_not_gt (Step'.2 (fv'.trans_lt h)))
    rcases le_or_gt j_cut (y i) with h' | h'
    · exact R.lower PJ (((h'.eq_or_lt.elim (fun t => (congrArg f t).le)
        (fun t => (P'.mono _ jG _ yG t).le)).trans_eq X').trans (e.shape.le _ s.le))
    exact h.lower PJ (le_of_not_gt (Step'.2 ((fv'.trans (e.shape.le _ s.le)).trans_lt h')))
  let F' := {o, v, j_cut} ∪ F
  have Inc : F' ⊆ T := by
    intro z h
    simp only [F', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (rfl | rfl | rfl) | h <;> simp [T, *]
  have U' (z) (h : z ∈ F') : z ≤ j_cut := by
    simp only [F', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (rfl | rfl | rfl) | h
    exacts [botElem_le hreg _, K.le, le_rfl, LF _ h]
  obtain ⟨g, E, Gv, _, Same⟩ := tighten_last_pair_at hreg U (P'.restrict (Inc.trans I)) op.le
    (by simp [F']) (by simp [F']) K U' (fun _ h => Low _ (Inc h)) Mv Step' (fc.le.trans B) R' fv P bv
  exact ⟨g, E.restrict Finset.subset_union_right, (Same _ (by simp [F']) (op.trans pv)).trans fo, Gv⟩


#print axioms swept_motion_immediate
#print axioms swept_immediate_first
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
