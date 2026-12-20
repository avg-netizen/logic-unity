import LogicUnity.CrossRepo.JointPinsClosureAfterImmediate

/-!
# A reach passing an activated roof forces arbitrary interior length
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

omit [WellFoundedLT Ω] in
theorem span_limit (g : a < b) (L : ∀ z < b, ∃ x, z < x ∧ x < b) (n : ℕ) :
    ∃ x, Span n a x ∧ x < b := by
  induction n with
  | zero => exact ⟨_,le_refl _,g⟩
  | succ _ ih =>
    obtain ⟨z,T,K⟩ := ih
    obtain ⟨x,X,W⟩ := L z K
    exact ⟨_,⟨_,T,X⟩,W⟩

theorem reach_dense (R : Reach b c) (l : b < c) (z : Ω) (k : z < b) :
    ∃ x, z < x ∧ x < b := by
  classical
  let F : Finset Ω := {z,b}
  have X : z ∈ F := by simp [F]
  have Y : b ∈ F := by simp [F]
  obtain ⟨f,H⟩ := R.respond F (by
    intro u m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    exacts [k.trans l,l])
  exact ⟨_,(H.fix _ X k).ge.trans_lt (H.mono _ X _ Y k),H.bound _ Y⟩

include hreg in
theorem AfterBound.short (D : AfterBound n a v) : ShortMotions a v := by
  classical
  intro s x y z M l h R
  let F : Finset Ω := {a,x,y,s}
  obtain ⟨f,H⟩ := R.respond F (by
    intro u m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans (M.hi.trans l)),M.1.trans (M.hi.trans l),
      M.hi.trans l,l])
  have Q : PosCopy y y F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have X : a ∈ F := by simp [F]
  have Y : x ∈ F := by simp [F]
  have Z : s ∈ F := by simp [F]
  have G := M.map Q X Y (by simp [F]) Z
  rw [Q.fix _ X (M.lo.trans M.1),Q.fix _ Y M.1] at G
  have A : Age a x z := E.comp (age_motion M) (R.param (M.lo.trans M.1))
  have L := Q.bound _ Z
  obtain ⟨_,W,V⟩ := span_limit L (reach_dense R (M.hi.trans l)) n
  exact D _ _ _ _ G (W.end_le (V.trans (M.hi.trans l)).le) h
    (age_part hreg A (G.1.trans G.hi).le (L.trans (M.hi.trans l)).le le_rfl)

theorem CappedBand.after_cap (D : CappedBand hreg q d a p c t δ b r u w)
    (T : AfterBound n a w) :
    ∃ v, Age a w v ∧ CappedEnd hreg q d a p c t δ b r u w v ∧ AfterBound n a v := by
  obtain ⟨v,A,V,G,Q,L⟩ := D.roof hreg
  have J := T.transport A
  exact ⟨v,A,⟨D,A.le,V,G,Q,L,J.short hreg,J.no_over hreg L⟩,J⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.span_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.reach_dense
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterBound.short
#print axioms LogicUnity.CrossRepo.JointPinsClosure.CappedBand.after_cap
