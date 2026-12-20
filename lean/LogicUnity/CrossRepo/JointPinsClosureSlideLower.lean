import LogicUnity.CrossRepo.JointPinsClosureSuccessorLevel

/-!
# Lowering the roof of a row at a sliding successor

For a nontrivial row with both roofs at p, the immediate predecessor
q cannot be fixed on all finite tests. Such a fixed point would
extend the row by a last fixed proper pair, excluding all earlier
movement. Hence the whole row admits responses strictly below q.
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


open JointPinsSuccInsertInduction (CanSlideUp insertAt insertAt_lt insertAt_self)

theorem slide_compress (A : CanSlideUp a p) (w : q ⋖ p)
    (e : E n x y) (X : x n = p) (Y : y n = p)
    (L : ∀ i < n, y i < q) (D : ∃ i < n, x i < y i) :
    Compresses (Response n x y E E) (y n) q (y n) := by
  classical
  obtain ⟨i,j,k⟩ := D
  by_contra U
  unfold Compresses at U
  push Not at U
  obtain ⟨B,H,T⟩ := U
  have V : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ (q ∈ F → f q = q) := by
    intro F low
    let G := insert q (B ∪ F)
    have Q : q ∈ G := Finset.mem_insert_self _ _
    have W : B ⊆ G := fun _ m => by simp [G,m]
    have R : F ⊆ G := fun _ m => by simp [G,m]
    obtain ⟨f,J⟩ := e.respond G (by
      intro z m
      simp only [G,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|m|m
      exacts [w.lt.trans_eq Y.symm,H _ m,low _ m])
    have K : PosCopy (x n) (x 0) G f := ⟨J.mono,J.fix,J.bound,J.keep⟩
    have M := K.restrict R
    obtain ⟨z,m,u,r⟩ := T _ _ J W
    refine ⟨f,⟨M.mono,M.fix,fun _ t l => J.pin _ t (R l),M.bound,M.keep⟩,fun _ =>
      le_antisymm (w.le_of_lt ((J.bound _ Q).trans_eq X)) ?_⟩
    rcases (w.le_of_lt (u.trans_eq Y)).eq_or_lt with rfl|g
    · exact r
    exact r.trans (J.mono _ (W m) _ Q g).le
  have M := insert_last e (Nat.zero_lt_of_lt j) (w.lt.trans_eq X.symm)
    (fun _ h => (e.shape.le _ h.le).trans_lt (L _ h)) le_rfl
    (w.lt.trans_eq Y.symm) V
  have R := slide_before A w M j (Nat.lt_succ_self n) (insertAt_self ..) (insertAt_self ..)
  rw [insertAt_lt j,insertAt_lt j] at R
  exact k.ne R

theorem slide_lower (A : CanSlideUp a p) (w : q ⋖ p)
    (e : E n x y) (X : x n = p) (Y : y n = p)
    (L : ∀ i < n, y i < q) (D : ∃ i < n, x i < y i) :
    E n (Function.update x n q) y :=
  (compress_end e (w.lt.trans_eq X.symm) (slide_compress A w e X Y L D)).2

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.slide_lower
