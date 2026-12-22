import LogicUnity.CrossRepo.JointPinsClosureSourceAnchor

/-!
# Marking the last input at or below each output separately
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

variable (U : QuietObstruction q d t δ) (D : SourceWindow (botElem hreg) d p j t δ)
include U D hreg

theorem SourceWindow.stop (G : p ≤ v) (K : v < j) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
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

theorem SourceWindow.cover (E : SourcePivot d p c r) (C₀ : c ≤ j) (J : LeastObstructionBound δ)
    (G : r ≤ v) (Y : v < c) : ChainCover d r v j δ := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    have K := Y.trans_le C₀
    rcases G.eq_or_lt with rfl|g
    · exact .self ⟨_,K,AnchorTest.base _ _⟩ K
    by_cases X : Step v
    · obtain ⟨b,W⟩ := X
      have L := W.le_of_lt g
      exact (ih _ W.lt L (W.lt.trans Y)).next W K L
    rcases D.split hreg U (E.low.trans G) K with M|⟨u,b,h,L,A,R,N⟩
    · exact .self (D.anchor hreg U E C₀ G Y (.inl M) X) K
    have H := (reach_le R).trans_lt K
    have F := (reach_le R).eq_or_lt.elim (fun e => e.symm ▸ X) (no_step_of_reach R)
    obtain ⟨l,B,V⟩ := D.node hreg F H L A h
    have X : r ≤ b := by
      have S' := L.low.trans_lt A.lt
      exact le_of_not_gt fun k => N (((E.active hreg D.active).before hreg
        (R.lower k.le G) S'.le).resolve_left S'.ne')
    have T := D.anchor hreg U E C₀ X ((reach_le R).trans_lt Y) (.inr ⟨u,h,L,A⟩) F
    have W := (B.relative hreg U L.low N).anchor d
    refine ⟨l,B.top.2 R,V,T.trans W X V,?_⟩
    intro n x y i e s₀ s b' w k
    have Y := L.low.trans_lt A.lt
    exact (B.row.ordinary hreg N Y).quiet hreg U J Y N B.top (V.trans_le D.bound)
      e s₀ s ((reach_le R).trans b') w k

theorem SourceWindow.before (J : LeastObstructionBound δ) :
    SourceBefore (o) d p j δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ⟨D.supply.markers D.active D.parent,D.active,?_,fun _ g k _ => D.stop hreg U g k,
    fun _ E => ⟨fun _ => D.cover hreg U E le_rfl J,fun _ g k _ l b =>
      (D.stop hreg U (E.low.trans g) k l b).raise_target E.low⟩⟩
  intro w g k
  obtain ⟨a,L⟩ := exists_covBy_of_noMaxOrder w
  have b := le_of_not_gt (L.2 k)
  obtain ⟨v,T⟩ := D.pivot hreg U (g.trans_lt L.lt) b
    (fun _ _ M => D.supply.last_step M L b)
  have W := L.le_of_lt T.high
  exact ⟨_,_,b,T,W,D.cover hreg U T b J W L.lt⟩

theorem SourceWindow.finish (J : LeastObstructionBound δ) (N : ¬Step j) :
    ∃ l, SourceChild (o) d p j t δ l := by
  exact (D.before hreg U J).child hreg U D.parent (D.parent_row hreg U)
    D.bound D.active.low N

#print axioms SourceWindow.cover
#print axioms SourceWindow.before
#print axioms SourceWindow.finish

end LogicUnity.CrossRepo.JointPinsClosure
