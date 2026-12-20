import LogicUnity.CrossRepo.JointPinsClosureTailFar

/-!
# Lifting a rooted response through the finite interval

The induction step at a fixed proper anchor needs the smaller
reset only. Earlier coordinates retain their responses, whether
or not those responses act as the identity below q.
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


variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ} {X Y : ℕ → Ω}

def FixFinite (q : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
    ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, FiniteLayer q z → f z = z

include hreg in
theorem RootReset.finite (D : LongRigid (o) q)
    (e : E n x y) (j : i < n) (X : x i = q) (Y : y i = q)
    (J : RootReset q (x n)) : FixFinite q n x y := by
  classical
  intro F low
  obtain ⟨B,V,C',L⟩ := close_test (insert q F)
  have Q := V (Finset.mem_insert_self _ _)
  have I : F ⊆ B := fun _ m => V (Finset.mem_insert_of_mem m)
  have g := Y.symm.trans_lt (e.shape.right _ _ j le_rfl)
  obtain ⟨f,H⟩ := e.respond B (by
    intro z m
    obtain ⟨r,p,h⟩ := L _ m
    exact h.trans_lt ((Finset.mem_insert.mp p).elim (fun b => b.trans_lt g) (low _)))
  have K := H.pin _ j.le (show y i ∈ B from Y.symm ▸ Q)
  rw [Y,X] at K
  have M : RootMap q (x n) (x 0) B f := ⟨⟨H.mono,H.fix,H.bound,H.keep⟩,C',Q,K⟩
  have U := (J _ B f M).restrict I
  refine ⟨_,⟨U.mono,U.fix,?_,U.bound,U.keep⟩,fun _ _ h => tail_in h⟩
  intro z h m
  by_cases t : FiniteLayer q (y z)
  · rw [tail_in t]
    have h' := h.lt_of_ne fun b => (low _ m).ne (congrArg y b)
    exact (marked_finite e (anchor_mark e j X Y) h (D.pass hreg e h' t)).symm
  exact (tail_out t).trans (H.pin _ h (I m))

theorem FixFinite.exchange (D : FixFinite q n X Y) (h : Shape n x y)
    (L : x n = X n) (U : y n = Y n)
    (k : x 0 = X 0 ∨ X 0 = q ∧ FiniteLayer q (x 0))
    (J : ∀ j < n, x j = X j ∧ y j = Y j ∨ x j = y j ∧ FiniteLayer q (y j)) :
    E n x y := by
  refine unfold_E.mpr ⟨h,?_⟩
  intro F low
  obtain ⟨f,H,M⟩ := D F (fun _ m => (low _ m).trans_eq U)
  refine ⟨f,H.mono,?_,?_,fun _ m => (H.bound _ m).trans_eq L.symm,H.keep⟩
  · intro z m e
    rcases lt_or_ge z (X 0) with l|l
    · exact H.fix _ m l
    obtain ⟨a,b⟩ := k.resolve_left fun t => (e.trans_eq t).not_ge l
    exact M _ m (b.lower (a.ge.trans l) e.le)
  intro j r m
  have d := r.lt_of_ne fun e => (low _ m).ne (congrArg y e)
  rcases J _ d with ⟨a,b⟩|⟨a,b⟩
  · rw [b,a]
    exact H.pin _ r (b ▸ m)
  exact (M _ m b).trans a.symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootReset.finite
