import LogicUnity.CrossRepo.JointPinsClosureShiftLonger
import LogicUnity.CrossRepo.JointPinsClosureBlockThrough

/-!
# A finite reach maximum gives a test through that very maximum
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

theorem ReachSpan.limit (H : ReachSpan (n+1) j) : ¬Step j := by
  obtain ⟨v,R,w,T,g⟩ := H
  exact no_step_of_reach R (T.le.trans_lt g)

def LowerBases (q d a p c t δ b r u w v j : Ω) :=
  ∀ z, u < z → z < j → ¬Step z → MovingBase hreg q d a p c t δ b r u w v z

def FiniteBelow (u j : Ω) :=
  ∀ z, u < z → z < j → ¬∀ n, ReachSpan n z

theorem LowerBases.lower (H : LowerBases hreg q d a p c t δ b r u w v j) (t' : k ≤ j) :
    LowerBases hreg q d a p c t δ b r u w v k :=
  fun _ g h => H _ g (h.trans_le t')

theorem FiniteBelow.lower (H : FiniteBelow u j) (b : k ≤ j) : FiniteBelow u k :=
  fun _ g h => H _ g (h.trans_le b)

variable (D : MovingBase hreg q d a p c t δ b r u w v j)
include D

theorem MovingBase.repeats (A : LowerBases hreg q d a p c t δ b r u w v j)
    (H : ReachSpan (n+1) j)
    (P : ∀ y, u ≤ y → y < j → ∃ z, y < z ∧ z < j ∧ ReachSpan (n+1) z) :
    ReachSpan (n+2) j := by
  apply D.longer hreg H
  intro y k
  obtain ⟨z,p,l,R⟩ := P _ (le_max_left _ _) (max_lt D.roof.lt k)
  obtain ⟨g,t⟩ := max_lt_iff.mp p
  exact ⟨_,t,l,(A _ g l R.limit).roof,R⟩

theorem MovingBase.finite_block (A : LowerBases hreg q d a p c t δ b r u w v j)
    (B : ¬∀ n, ReachSpan n j) :
    ∃ l, j < l ∧ FiniteLayer j l ∧ IsGreatest {z | Reach j z} l ∧ BlockThrough d u j l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder j
  obtain ⟨n,l,T,G⟩ := finite_reach_of_gap B
  have R : Reach j l := G.1
  have h := W.lt.trans_le (G.2 (D.step_up hreg W))
  refine ⟨_,h,⟨_,T⟩,G,?_⟩
  cases n with
  | zero => exact (h.ne (iterSucc_zero.mp T)).elim
  | succ n =>
    have N : ¬ReachSpan (n+2) j := by
      rintro ⟨y,V,H⟩
      exact (Nat.not_succ_le_self _)
        ((H.end_le (G.2 V)).max_steps T)
    have Q := mt (D.repeats hreg A (show ReachSpan (n+1) j from ⟨_,R,span_of_steps T⟩)) N
    push Not at Q
    obtain ⟨z,s,k,L⟩ := Q
    exact (D.tested _ s k).reach k R (span_of_steps T) L

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachSpan.limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LowerBases.lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteBelow.lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.repeats
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.finite_block
