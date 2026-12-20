import LogicUnity.CrossRepo.JointPinsClosureAnchorMark

/-!
# Extending anchor responses to the full finite interval

An anchored row has no moved finite pin. Resetting finite
successors in a response therefore preserves all its pin equations.
This transfers the reset law at the smaller source roof to the row.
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

def ResetsAt (q a : Ω) :=
  ∀ F f, Based q a F f → PosCopy a q F (backTo q f)

def FixLayer (q : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
    ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, NearLayer q z → f z = z

include hreg in
theorem AnchorThrough.finite (A : AnchorThrough q c) (D : LongRigid (o) q)
    (e : E n x y) (j : i < n) (X : x i = q) (Y : y i = q)
    (v : y n < c) (J : ResetsAt q (x n)) : FixLayer q n x y := by
  classical
  intro F low
  obtain ⟨B,V,C',L⟩ := close_test (insert q F)
  have Q := V (Finset.mem_insert_self _ _)
  have I : F ⊆ B := fun _ m => V (Finset.mem_insert_of_mem m)
  have g := Y.symm.trans_lt (e.shape.right _ _ j le_rfl)
  obtain ⟨f,H,W⟩ := A _ _ _ e v _ j Y B (by
    intro z m
    obtain ⟨r,p,h⟩ := L _ m
    exact h.trans_lt ((Finset.mem_insert.mp p).elim (fun b => b.trans_lt g) (low _)))
  have M : Based q (x n) B f :=
    ⟨⟨H.mono,fun _ m k => W _ m k.le,H.bound,H.keep⟩,C',Q,W _ Q le_rfl⟩
  have U := (J B f M).restrict I
  refine ⟨_,⟨U.mono,?_,?_,U.bound,U.keep⟩,fun _ _ h => back_low h⟩
  · intro z m h
    by_cases t : NearLayer q z
    · exact back_low t
    exact (back_high t).trans (H.fix _ (I m) h)
  intro z h m
  have P := H.pin _ h (I m)
  by_cases t : NearLayer q (y z)
  · rw [back_low t]
    rcases t with l|l
    · exact (W _ (I m) l.le).symm.trans P
    have h' := h.lt_of_ne fun b => (low _ m).ne (congrArg y b)
    exact (marked_finite e (anchor_mark e j X Y) h (D.pass hreg e h' l)).symm
  exact (back_high t).trans P

theorem anchor_unmoved (j : i < n)
    (X : x i = y i) (W : E n (Function.update x i q) (Function.update y i q))
    (h : m ≤ n) (U : FiniteLayer q (x m)) : x m = y m := by
  by_cases d : m = i
  · rwa [d]
  have t : Function.update x i q m = x m := Function.update_of_ne d _ _
  have K := marked_finite W (anchor_mark W j (Function.update_self ..)
    (Function.update_self ..)) h (t.symm ▸ U)
  rwa [t,Function.update_of_ne d] at K

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.AnchorThrough.finite
