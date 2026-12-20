import LogicUnity.CrossRepo.JointPinsClosurePinShortMark

/-!
# Extending the induction through finite tails above a pin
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


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

theorem EarlierShort.short_nodes (N : EarlierShort (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) : EarlierShortTests (o) d j t δ := by
  intro v K
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro W u L A
    have N' : EarlierShort (o) d v := fun _ h => N _ (h.trans K)
    have X : EarlierShortTests (o) d v t δ := fun _ h => ih _ h (h.trans K)
    have T : ShortWindow (o) d u v t δ := ⟨L,A,K.le.trans B,N',X⟩
    exact T.finish hreg U J W

theorem EarlierShort.short_window (N : EarlierShort (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) (A : ReachParent p j) (L : ChainActive (o) d p) :
    ShortWindow (o) d p j t δ := ⟨L,A,B,N,EarlierShort.short_nodes hreg N U J B⟩

theorem ShortWindow.high (U : QuietObstruction q d t δ) (D : ShortWindow (o) d p j t δ)
    (J : LeastObstructionBound δ) (R : Reach p t)
    (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (g : q < x i) (m : x i < y i) (b : y i ≤ t) : j ≤ x i := by
  have X := D.active.quiet hreg U (reach_le R)
  have H := U.minimal.above_quiet hreg U.base e h v s g m b X R
  have Y := (U.minimal.local_lower hreg U.base e h v s g m b).1
  have W := h.trans_le (e.shape.le _ le_rfl)
  have A := D.active.low.trans H.le
  have L := ((U.limit.reach hreg U.lt.le).2.lower A (m.le.trans b))
  have M := (row_system hreg e s ((botElem_le hreg _).trans_lt U.limit.1) L).interior
    hreg (U.limit.rigid hreg U.lt U.base.bound) Y W
  obtain ⟨P,_⟩ := (D.parent_row hreg U e v s (H.trans m).le b
    (R.lower (H.trans m).le b) M).resolve_right (by
      intro X
      have E := b.eq_or_lt.resolve_right fun r => X.step.2 r W
      exact Y.ne E)
  have Z := D.bound.trans_lt W
  by_cases T : FreeNonstep (o) d p j
  · exact le_of_not_gt fun k => m.ne ((D.before hreg U T J).fixed hreg U e v Z.le
      (.inl Z) s D.active.low H.le k D.bound M P)
  unfold FreeNonstep at T
  push Not at T
  obtain ⟨u,r,c,N,Q,k,T⟩ := T
  have S' := D.ends.singles hreg _ D.parent.lt Q
  have A' := S'.parent hreg T r
  rcases lt_or_ge (x i) u with a|a
  · have Y := c.le.trans D.bound
    have L := EarlierShort.short_window hreg
      (show EarlierShort (o) d u from fun _ z => D.ends _ (z.trans c))
      U J Y A' D.active
    exact (m.ne ((L.before hreg U (L.free hreg N) J).fixed hreg U e v (c.trans Z).le
      (.inl (c.trans Z)) s D.active.low H.le a Y M P)).elim
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l,K⟩ := exists_covBy_of_noMaxOrder u
  have F := (D.ends _ D.parent.lt Q).finite T r
    (R.lower H.le (m.le.trans b)) a
  have Y := S'.mark hreg (T.pull (reach_refl _) r K) r K e s a
    (R.lower (H.trans m).le b) ((le_of_not_gt (K.2 c)).trans_lt Z) P
  exact (m.ne (marked_finite e Y s.le F)).elim

theorem ShortWindow.strict (U : QuietObstruction q d t δ)
    (D : ShortWindow (o) d p j t δ) (J : LeastObstructionBound δ)
    (R : Reach p t) : j < t := by
  obtain ⟨_,_,_,_,e,h,v,s,g,m,b⟩ := QuietObstruction.high_witness U
  exact (D.high hreg U J R e h v s (U.limit.1.trans g) m b).trans_lt (m.trans_le b)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierShort.short_nodes
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortWindow.high
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortWindow.strict
