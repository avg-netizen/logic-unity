import LogicUnity.CrossRepo.JointPinsClosureInfiniteGap

/-!
# The first infinite reach occurs at the least point of every finite accumulation depth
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

/-- Finite iteration of taking points of accumulation strictly above u. -/
def LimitDepth (u : Ω) : ℕ → Ω → Prop
  | 0, z => u < z
  | n+1, z => u < z ∧ ∀ y, u ≤ y → y < z → ∃ x, y < x ∧ x < z ∧ LimitDepth u n x

omit [WellFoundedLT Ω] in
theorem LimitDepth.lt (T : LimitDepth u n j) : u < j := by
  cases n with
  | zero => exact T
  | succ n => exact T.1

omit [WellFoundedLT Ω] in
theorem LimitDepth.limit (T : LimitDepth u (n+1) j) : ¬Step j := by
  rintro ⟨z,H⟩
  obtain ⟨_,g,h,_⟩ := T.2 _ (H.le_of_lt T.lt) H.lt
  exact H.2 g h

variable (D : InfiniteBase hreg q d a p c t δ b r u w v j)
include D

theorem InfiniteBase.depth (g : u < k) (h : k ≤ j) :
    ReachSpan n k ↔ LimitDepth u n k := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have A (x) (p₀ : u < x) (a₀ : x ≤ j) (N : ¬Step x) :
      MovingBase hreg q d a p c t δ b r u w v x := by
    rcases a₀.eq_or_lt with rfl|l
    · exact D.toMovingBase
    exact D.earlier _ p₀ l N
  induction n generalizing k with
  | zero => exact iff_of_true (ReachSpan.base _) g
  | succ n ih =>
    by_cases K : Step k
    · exact iff_of_false (fun R => R.limit K) (fun R => R.limit K)
    have V := A _ g h K
    cases n with
    | zero =>
      obtain ⟨z,H⟩ := exists_covBy_of_noMaxOrder k
      refine iff_of_true ⟨_,V.step_up hreg H,span_of_steps (iterSucc_one.mpr H)⟩ ⟨g,?_⟩
      intro y l p
      have U : ∃ x, y < x ∧ x < k := by
        by_contra! X
        exact K ⟨_,p,fun _ i s => s.not_ge (X _ i)⟩
      obtain ⟨_,i,s⟩ := U
      exact ⟨_,i,s,l.trans_lt i⟩
    | succ n =>
      rw [V.span_iff hreg (D.earlier.lower hreg h)]
      refine ⟨fun T => ⟨g,?_⟩,?_⟩
      · intro y l p
        obtain ⟨_,i,s,R⟩ := T _ l p
        exact ⟨_,i,s,(ih (l.trans_lt i) (s.le.trans h)).mp R⟩
      intro T y l p
      obtain ⟨_,i,s,R⟩ := T.2 _ l p
      exact ⟨_,i,s,(ih (l.trans_lt i) (s.le.trans h)).mpr R⟩

theorem InfiniteBase.least_depth :
    IsLeast {x | ∀ n, LimitDepth u n x} j := by
  refine ⟨fun _ => (D.depth hreg D.roof.lt le_rfl).mp (D.spans _),?_⟩
  intro x V
  have g : u < x := V 0
  exact le_of_not_gt fun h => D.finite _ g h
    (fun _ => (D.depth hreg g h.le).mpr (V _))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LimitDepth.lt
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LimitDepth.limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.depth
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.least_depth
