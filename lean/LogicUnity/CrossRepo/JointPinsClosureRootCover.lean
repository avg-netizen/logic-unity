import LogicUnity.CrossRepo.JointPinsClosureRootQuiet
import LogicUnity.CrossRepo.JointPinsClosureEarlierRoots
import LogicUnity.CrossRepo.JointPinsClosureBlockThrough

/-!
# A tested endpoint above every earlier point, with rigidity inside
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

/-- Each point is covered by a tested endpoint. All proper pairs
remaining inside the covered interval agree at higher roofs. -/
def CoveredTo (d u k l : Ω) :=
  k ≤ l ∧ BlockThrough d u l l ∧ ∀ ⦃n⦄ ⦃x y : ℕ → Ω⦄ ⦃i⦄,
    E n x y → i < n → k ≤ x i → y i ≤ l → l < y n → x i = y i

theorem CoveredTo.self (H : BlockThrough d u k k) : CoveredTo d u k k :=
  ⟨le_rfl,H,fun {_ _ _ _} e s g h _ => (e.shape.le _ s.le).antisymm (h.trans g)⟩

theorem CoveredTo.succ (H : CoveredTo d u k l) (G : k ⋖ z') (V : l < j) (W : z' < j) :
    ∃ b, b < j ∧ CoveredTo d u z' b := by
  rcases H.1.eq_or_lt with rfl|h
  · exact ⟨_,W,.self ((H.2.1.enlarge G.le).next G le_rfl)⟩
  exact ⟨_,V,le_of_not_gt (G.2 h),H.2.1,
    fun {_ _ _ _} e s g => H.2.2 e s (G.le.trans g)⟩

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
variable (A : EarlierRoots hreg q d a p c t δ b r u w v j)
include D A

theorem EarlierRoots.cover (Z : FreeStart u j) (V : j ≤ v)
    (g : u ≤ k) (h : k < j) : ∃ l, l < j ∧ CoveredTo d u k l := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rcases g.eq_or_lt with rfl|g
    · exact ⟨_,h,.self ⟨∅,by simp,fun _ _ _ _ _ _ => id⟩⟩
    by_cases H : Step k
    · obtain ⟨z,Y⟩ := H
      obtain ⟨_,W,T⟩ := ih _ Y.lt (Y.le_of_lt g) (Y.lt.trans h)
      exact T.succ Y W h
    obtain ⟨z,b,Y,R⟩ := first_reaching g
    have s := reach_le R
    have p' := s.trans_lt h
    have N := s.eq_or_lt.elim (fun e => e.symm ▸ H) (no_step_of_reach R)
    have L := A _ b p' N Y
    obtain ⟨l,F,B⟩ := L.top_reach hreg
    have U := (A.lower hreg p'.le).lifts hreg D (p'.le.trans V)
    have X := Z.before b p' B.1
    have W := X.trans_le (V.trans (D.upper hreg))
    exact ⟨l,X,B.2 R,L.end_test hreg U F B,
      fun {_ _ _ _} e a g => L.quiet hreg B W e a (s.trans g)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.CoveredTo.self
#print axioms LogicUnity.CrossRepo.JointPinsClosure.CoveredTo.succ
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRoots.cover
