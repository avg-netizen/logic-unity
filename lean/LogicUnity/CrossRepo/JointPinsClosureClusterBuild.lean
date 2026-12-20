import LogicUnity.CrossRepo.JointPinsClosureClusterWindow

/-!
# Finite tests at children and isolated moving limits in a common induction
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
variable (U : QuietObstruction q d t δ) (D : IsolatedWindow (botElem hreg) d p j t δ)
include U D

theorem IsolatedWindow.anchor (G : p ≤ v) (K : v < j)
    (M : ChainActive (o) d v) (N : ¬Step v) : AnchoredBefore d p v j := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases G.eq_or_lt with rfl|g
    · exact ⟨_,K,AnchorTest.base _ _⟩
    have X := M.resolve_left (D.active.low.trans_lt g).ne'
    have R := D.parent.reach.lower g.le K.le
    by_cases Q : ReachCofinal v v
    · have H := D.earlier.rows hreg U D.isolated D.bound
      have E' : EarlierRows (o) d v t δ := fun _ h => H _ (h.trans K)
      have I := D.isolated _ K X
      have L := E'.limit hreg U (K.le.trans D.bound) X Q I
      have T : ClusterTests d p v j := by
        refine ⟨D.active.low,g,R,?_,?_⟩
        · intro w W
          exact lt_of_not_ge fun h => D.parent.gap _ g K (W.lower K.le h)
        intro b f h W
        exact ih _ h f.le (h.trans K) (M.before hreg W (D.active.low.trans f.le))
          (no_step_of_reach W h)
      exact T.isolated_anchor hreg U L X I
    obtain ⟨u,h,A⟩ := reach_parent_of_gap hreg R g Q
    have Y := M.before hreg A.reach (D.active.low.trans h)
    obtain ⟨l,B,V⟩ := D.node hreg N K Y A h
    exact (ih _ A.lt h (A.lt.trans K) Y (no_step_of_reach A.reach A.lt)).trans B.test h V

theorem IsolatedWindow.stop (G : p ≤ v) (K : v < j) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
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
  have B := B.ordinary hreg L.low N
  have Y := B.relative hreg U L.low N
  exact T.branch hreg U L.low A R B.top V D.bound W Z
    (.of_relative (L.low.trans_lt A.lt) B.longer.le Y)

theorem IsolatedWindow.cover (J : LeastObstructionBound δ) (G : p ≤ v) (K : v < j) :
    ChainCover d p v j δ := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases G.eq_or_lt with rfl|g
    · exact .self ⟨_,K,AnchorTest.base _ _⟩ K
    by_cases X : Step v
    · obtain ⟨b,W⟩ := X
      have L := W.le_of_lt g
      exact (ih _ W.lt L (W.lt.trans K)).next W K L
    rcases D.split hreg U G K with M|⟨u,b,h,L,A,R,N⟩
    · exact .self (D.anchor hreg U G K M X) K
    have H := (reach_le R).trans_lt K
    have F := (reach_le R).eq_or_lt.elim (fun e => e.symm ▸ X) (no_step_of_reach R)
    obtain ⟨l,B,V⟩ := D.node hreg F H L A h
    have B := B.ordinary hreg L.low N
    have M := D.anchor hreg U h (A.lt.trans H) L (no_step_of_reach A.reach A.lt)
    have T := M.trans B.test h V
    have W := (B.relative hreg U L.low N).anchor d
    refine ⟨l,B.top.2 R,V,T.trans W (h.trans A.lt.le) V,?_⟩
    intro n x y i e r s b' w k
    exact B.row.quiet hreg U J (L.low.trans_lt A.lt) N B.top (V.trans_le D.bound)
      e r s ((reach_le R).trans b') w k

theorem IsolatedWindow.before (J : LeastObstructionBound δ) : ChainBefore d p j δ :=
  ⟨fun _ => D.cover hreg U J,fun _ g k _ => D.stop hreg U g k⟩

theorem IsolatedWindow.finish (J : LeastObstructionBound δ) (N : ¬Step j)
    (I : AnyMotion (o) d j → IsolatedCluster (o) d j) : ∃ l, TestedChild (o) d p j t δ l :=
  (D.before hreg U J).tested hreg U D.parent D.bound (D.parent_row hreg U) D.active D.isolated I N

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.IsolatedWindow.anchor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.IsolatedWindow.stop
#print axioms LogicUnity.CrossRepo.JointPinsClosure.IsolatedWindow.cover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.IsolatedWindow.before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.IsolatedWindow.finish
