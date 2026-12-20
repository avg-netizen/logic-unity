import LogicUnity.CrossRepo.JointPinsClosureFiniteLayer

/-!
# Simultaneous reset of all finite successors

A copy fixing the prefix through q can only raise the finite
successors represented on a predecessor-closed test. Restoring
all of them together preserves order and bounds.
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


variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ}

def NearLayer (q a : Ω) := a < q ∨ FiniteLayer q a

omit [WellFoundedLT Ω] in
theorem NearLayer.of_le (h : a ≤ q) : NearLayer q a :=
  h.lt_or_eq.elim Or.inl fun r => .inr (r.symm ▸ FiniteLayer.base q)

omit [WellFoundedLT Ω] in
theorem NearLayer.down (D : NearLayer q a) (k : b ≤ a) : NearLayer q b := by
  rcases lt_or_ge b q with j|j
  · exact .inl j
  exact .inr ((D.resolve_left (j.trans k).not_gt).lower j k)

omit [WellFoundedLT Ω] in
theorem NearLayer.step (D : NearLayer q a) (s : a ⋖ b) : NearLayer q b := by
  rcases D with h|h
  · exact .of_le (le_of_not_gt (s.2 h))
  exact .inr (h.next s)

omit [WellFoundedLT Ω] in
theorem NearLayer.apart (D : NearLayer q a) (V : ¬NearLayer q b) : a < b :=
  lt_of_not_ge fun h => V (D.down h)

noncomputable def backTo (q : Ω) (f : Ω → Ω) (z : Ω) :=
  open Classical in if NearLayer q z then z else f z

omit [WellFoundedLT Ω] in
theorem back_low (D : NearLayer q a) : backTo q f a = a := if_pos D

omit [WellFoundedLT Ω] in
theorem back_high (D : ¬NearLayer q a) : backTo q f a = f a := if_neg D

structure Based (q a : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop where
  copy : PosCopy a q F f
  closed : ClosePred F
  root : q ∈ F
  fixed : f q = q

theorem Based.le (B : Based q a F f) (m : b ∈ F) (k : NearLayer q b) : b ≤ f b := by
  rcases k with h|h
  · exact (B.copy.fix _ m h).ge
  exact B.closed.lower h m B.copy.mono B.fixed

theorem Based.mono (B : Based q a F f) : OrderOn F (backTo q f) := by
  intro z i u j l
  by_cases h : NearLayer q u
  · rw [back_low h,back_low (h.down l.le)]
    exact l
  rw [back_high h]
  by_cases k : NearLayer q z
  · rw [back_low k]
    exact (B.le i k).trans_lt (B.copy.mono _ i _ j l)
  rw [back_high k]
  exact B.copy.mono _ i _ j l

theorem Based.bound (B : Based q a F f) (m : b ∈ F) : backTo q f b < a := by
  by_cases k : NearLayer q b
  · rw [back_low k]
    exact (B.le m k).trans_lt (B.copy.bound _ m)
  rw [back_high k]
  exact B.copy.bound _ m

theorem Based.before (B : Based q a F f) (m : b ∈ F) (k : b ≤ q) :
    backTo q f b = f b := by
  rw [back_low (NearLayer.of_le k)]
  rcases k.eq_or_lt with rfl|k
  exacts [B.fixed.symm,(B.copy.fix _ m k).symm]

theorem Based.eq (B : Based q a F f) (m : b ∈ F)
    (k : q ≤ b → FiniteLayer q b → b = q) : backTo q f b = f b := by
  by_cases u : NearLayer q b
  · exact B.before m (u.elim LT.lt.le fun h => (k h.le h).le)
  exact back_high u

theorem Based.reach (B : Based q a F f) (m : b ∈ F) (R : Reach q b) :
    Reach q (f b) := by
  have U : Reach (f q) (f b) :=
    B.copy.keep _ _ _ R (fun _ _ => ⟨B.root,m⟩)
  rwa [B.fixed] at U

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Based.mono
