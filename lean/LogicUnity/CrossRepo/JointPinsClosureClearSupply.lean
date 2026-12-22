import LogicUnity.CrossRepo.JointPinsClosureClearMark

/-!
# Supplying all interval tests from the exclusion of a pin at a reach limit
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
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

variable (U : QuietObstruction q d t δ) (D : ClearFrame (botElem hreg) d j t δ)
include U D hreg

theorem ClearFrame.markers (Y : ChainActive (o) d p) (A : ReachParent p j) :
    SourceMarkers d p j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro c r T C₀ n x y i e s g R H Z B
  rcases T.low.eq_or_lt with rfl|h
  · exact B.here
  obtain ⟨b,L,P⟩ := T.site.resolve_left h.ne'
  have X := T.high.trans_le C₀
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  have M := P.start hreg Y L T.low
  obtain ⟨l,W,Q,I,E⟩ := D.interval_test hreg U A M L h X P K H Z
  have V := D.limits hreg U _ (P.lt.trans X) M P.cofinal
  have F := P.reach.lower L T.low
  have a := E.promote hreg U V M L P.lt (K.le.trans W)
    (reach_trans F (A.reach.lower (h.le.trans (K.le.trans W)) Q))
  refine a.mark hreg D.clear W M P K X e s g (reach_trans F R) I B.here ?_
  rcases L.eq_or_lt with rfl|L
  · exact B.here
  exact B.prior _ (P.trim hreg L (R.lower T.low (g.trans (e.shape.le _ s.le))))

theorem ClearFrame.supply : SourceSupply (o) d j t δ :=
  ⟨D.limits hreg U,fun _ _ M _ h => D.last_plain hreg U M h,
    fun {_ _ _} => D.last_succ hreg U,fun {_ _ _} T Y M => T.pinned hreg U Y M D,
    fun {_} => D.markers hreg U⟩

omit D in
theorem ClearLimits.nodes (G : ClearLimits (o) d j) (J : LeastObstructionBound δ)
    (B : j ≤ t) : EarlierSourceTests (o) d j t δ := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro K W u L A
    have X : EarlierSourceTests (o) d v t δ := fun _ h => ih _ h (h.trans K)
    have F : ClearFrame (o) d v t δ := ⟨G.lower K.le,X,K.le.trans B⟩
    have T : SourceWindow (o) d u v t δ := ⟨L,A,F.bound,F.supply hreg U,X⟩
    exact T.finish hreg U J W

omit D in
theorem ClearLimits.window (G : ClearLimits (o) d j) (J : LeastObstructionBound δ)
    (B : j ≤ t) (A : ReachParent p j) (L : ChainActive (o) d p) :
    SourceWindow (o) d p j t δ := by
  have X := G.nodes hreg U J B
  have F : ClearFrame (o) d j t δ := ⟨G,X,B⟩
  exact ⟨L,A,B,F.supply hreg U,X⟩

#print axioms ClearFrame.markers
#print axioms ClearFrame.supply
#print axioms ClearLimits.nodes
#print axioms ClearLimits.window

end LogicUnity.CrossRepo.JointPinsClosure
