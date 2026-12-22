import LogicUnity.CrossRepo.JointPinsClosureEdgeAnchor

/-!
# Successive intervals cut at pinned inputs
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

variable (U : QuietObstruction q d t δ) (D : EdgeWindow (botElem hreg) d p j t δ)
include U D hreg

theorem EdgeWindow.stop (G : p ≤ v) (K : v < j) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  rcases D.split hreg U G K with M|⟨u,b,g,L,A,R,N⟩
  · exact D.stop_active hreg U G K M W Z
  have H := (reach_le R).trans_lt K
  have T := D.stop_active hreg U g (A.lt.trans H) L W Z
  by_cases X : Step b
  · have E := (reach_le R).eq_or_lt.resolve_right fun h => no_step_of_reach R h X
    subst v
    exact T.step hreg U L.low A X K D.bound W Z
  obtain ⟨l,B,V⟩ := D.node hreg X H L A g
  have Y := B.relative hreg U L.low N
  exact T.branch hreg U L.low A R B.top V D.bound W Z
    (.of_relative (L.low.trans_lt A.lt) B.longer.le Y)

theorem EdgeWindow.cover (E : Pivot (o) d p j r) (J : LeastObstructionBound δ)
    (G : r ≤ v) (K : v < j) : ChainCover d r v j δ := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases G.eq_or_lt with rfl|g
    · exact .self ⟨_,K,AnchorTest.base _ _⟩ K
    by_cases X : Step v
    · obtain ⟨b,W⟩ := X
      have L := W.le_of_lt g
      exact (ih _ W.lt L (W.lt.trans K)).next W K L
    rcases D.split hreg U (E.low.trans G) K with M|⟨u,b,h,L,A,R,N⟩
    · exact .self (D.anchor hreg U E G K (.inl M) X) K
    have H := (reach_le R).trans_lt K
    have F := (reach_le R).eq_or_lt.elim (fun e => e.symm ▸ X) (no_step_of_reach R)
    obtain ⟨l,B,V⟩ := D.node hreg F H L A h
    have X : r ≤ b := by
      rcases E.at_pin with rfl|⟨_,Y,_⟩
      · exact h.trans A.lt.le
      exact le_of_not_gt fun k => Y.gap _ (h.trans_lt A.lt) k (R.lower k.le G)
    have T := D.anchor hreg U E X H (.inr ⟨u,h,L,A⟩) F
    have W := (B.relative hreg U L.low N).anchor d
    refine ⟨l,B.top.2 R,V,T.trans W X V,?_⟩
    intro n x y i e s₀ s b' w k
    have Y := L.low.trans_lt A.lt
    exact (B.row.ordinary hreg N Y).quiet hreg U J Y N B.top (V.trans_le D.bound)
      e s₀ s ((reach_le R).trans b') w k

theorem EdgeWindow.right (E : Pivot (o) d p j r) (J : LeastObstructionBound δ) :
    ChainBefore d r j δ :=
  ⟨fun _ => D.cover hreg U E J,fun _ g k _ l b =>
    (D.stop hreg U (E.low.trans g) k l b).raise_target E.low⟩

theorem EdgeWindow.cut (J : LeastObstructionBound δ) (G : p ≤ v) (K : v < j) :
    ∃ b a, b ≤ j ∧ Pivot (o) d p b a ∧ a ≤ v ∧ v < b ∧ ChainBefore d a b δ := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    obtain ⟨r,E⟩ := D.ends.pivot hreg D.parent.lt
    rcases le_or_gt r v with h|h
    · exact ⟨_,_,le_rfl,E,h,K,D.right hreg U E J⟩
    obtain ⟨_,B,_⟩ := E.at_pin.resolve_left (G.trans_lt h).ne'
    have Y : EdgeWindow (o) d p r t δ :=
      ⟨D.active,B,E.high.le.trans D.bound,fun _ w => D.ends _ (w.trans E.high),
        fun _ w => D.earlier _ (w.trans E.high)⟩
    obtain ⟨b,a,L,T,H,Q,W⟩ := ih _ E.high Y h
    exact ⟨_,_,L.trans E.high.le,T,H,Q,W⟩

theorem EdgeWindow.before (E : Pivot (o) d p j r) (J : LeastObstructionBound δ) :
    PivotBefore (o) d p j r δ :=
  ⟨E,D.ends,fun _ => D.cut hreg U J,D.right hreg U E J⟩

theorem EdgeWindow.finish (J : LeastObstructionBound δ) (N : ¬Step j) :
    ∃ l, EdgeChild (o) d p j t δ l := by
  obtain ⟨r,E⟩ := D.ends.pivot hreg D.parent.lt
  exact (D.before hreg U E J).child hreg U D.parent (D.parent_row hreg U)
    D.bound D.active.low N (D.stop hreg U E.low E.high le_rfl (.inr N))

#print axioms EdgeWindow.before
#print axioms EdgeWindow.finish

end LogicUnity.CrossRepo.JointPinsClosure
