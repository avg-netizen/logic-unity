import LogicUnity.CrossRepo.JointPinsClosureClusterEscape

/-!
# Propagating conditional row agreement through isolated moving accumulations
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

/-- Earlier moving starts with cofinal predecessors are bounded away
from each moving input strictly below j. -/
def IsolatedBefore (z d j : Ω) :=
  ∀ v < j, AnyMotion z d v → IsolatedCluster z d v

def EarlierRows (z d j t δ : Ω) :=
  ∀ v < j, ¬Step v → ChainActive z d v → ConditionalRow z d v t δ

theorem ReachCofinal.no_step (Q : ReachCofinal j j) : ¬Step j := by
  rintro ⟨z,H⟩
  obtain ⟨_,A,B,_⟩ := Q _ H.lt
  exact H.2 A B

theorem EarlierRows.limit (E' : EarlierRows (o) d j t δ)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (M : AnyMotion (o) d j)
    (Q : ReachCofinal j j) (I : IsolatedCluster (o) d j) : GuardLimit d j t δ := by
  have h := M.choose_spec.1
  refine ⟨h,B,Q,?_,?_⟩
  · intro a g k R l L
    have X := ChainActive.before hreg (Or.inr M) R g
    have V := U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans h).le B) L)
    exact (E' a k (no_step_of_reach R k) X).along k R Q L V
  obtain ⟨r,s,H⟩ := I
  intro z b
  obtain ⟨a,g,k,R⟩ := Q _ (max_lt (max_lt h s) b)
  have l := (le_max_left _ _).trans_lt g
  have v := (le_max_left _ _).trans_lt l
  have X := ChainActive.before hreg (Or.inr M) R v.le
  have Y := E' _ k (no_step_of_reach R k) X
  exact ⟨_,(le_max_right _ _).trans_lt g,k,R,Y.complete R k Q.no_step
    (H _ ((le_max_right _ _).trans_lt l) k (X.resolve_left v.ne'))⟩

theorem GuardLimit.conditional (D : GuardLimit d j t δ)
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d j)
    (I : IsolatedCluster (o) d j) : ConditionalRow (o) d j t δ := by
  intro n x y i e V s g v R A
  rcases D.dichotomy hreg U e V s g v R A with B|⟨K,H⟩
  · refine Or.inl ⟨B,?_⟩
    intro m r h
    rcases h.eq_or_lt with t|t
    · exact marked_finite e B r (t.symm ▸ FiniteLayer.base _)
    exact D.before e V s g v R A r t
  have T := D.pin hreg U M H K v R
  have X := I.endPin hreg U D.bound M
  exact Or.inr ⟨K,T.active hreg M H.1,fun _ l => X T H.1 l,
    Or.inr ⟨X.parent hreg U M T H.1 v,T⟩⟩

theorem IsolatedBefore.ends (N : IsolatedBefore (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t)
    (M : AnyMotion (o) d v) (K : v < j) : EndPin v :=
  (N _ K M).endPin hreg U (K.le.trans B) M

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachCofinal.no_step
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRows.limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.conditional
#print axioms LogicUnity.CrossRepo.JointPinsClosure.IsolatedBefore.ends
