import LogicUnity.CrossRepo.JointPinsClosureOpenSlide

/-!
# Finite tests forcing a response to fix a position

A finite floor propagates fixed tests to predecessors. Failure to
propagate would allow compression below the base, hence the tested
position would have to be the immediate predecessor of the roof.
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


variable {i : ℕ}

def FixedTest (n : ℕ) (x y : ℕ → Ω) (b : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z < y n) ∧
    ∀ B f, Response n x y E E B f → A ⊆ B → f b = b

theorem fixed_test_of_pin (e : E n x y) (j : i < n) (k : x i = y i) :
    FixedTest n x y (y i) := by
  classical
  exact ⟨{y i},by simpa using e.shape.right _ _ j le_rfl,
    fun _ _ H T => (H.pin _ j.le (T (Finset.mem_singleton_self _))).trans k⟩

theorem FixedTest.exact (V : FixedTest n x y b) (e : E n x y) :
    ExactImage n x y b b := by
  classical
  obtain ⟨A,L,T⟩ := V
  intro F low
  obtain ⟨f,H⟩ := e.respond (A ∪ F) (fun _ k => (Finset.mem_union.mp k).elim (L _) (low _))
  have G : PosCopy (x n) (x 0) (A ∪ F) f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have R := G.restrict (Finset.subset_union_right (s₁:=A) (s₂:=F))
  exact ⟨f,⟨R.mono,R.fix,fun _ h m => H.pin _ h (Finset.mem_union_right _ m),R.bound,R.keep⟩,
    T _ _ H Finset.subset_union_left⟩

include hreg in
theorem FixedTest.immediate (V : FixedTest n x y b) (e : E n x y)
    (D : FiniteFloor (o) q) (U : FiniteLayer q b) (k : q < b) (h : b < y n)
    (C' : Compresses (Response n x y E E) (y n) q b) : b ⋖ y n := by
  classical
  obtain ⟨A,L,T⟩ := V
  let X := triple (o) b (y n)
  have W : E 2 X X := E.refl (trip_shape ((botElem_le hreg q).trans_lt k) le_rfl h).left
  refine D.compress_immediate hreg (i:=1) U W (by decide) k ?_
  intro F low
  obtain ⟨B,f,H,Y,R⟩ := C' (A ∪ F)
    (fun _ m => (Finset.mem_union.mp m).elim (L _) (low _))
  have Z : F ⊆ B := fun _ m => Y (Finset.mem_union_right _ m)
  have P : PosCopy (x n) (x 0) B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have J := P.restrict Z
  refine ⟨F,f,⟨J.mono,fun z _ l => (no_bottom hreg z l).elim,?_,
    fun _ m => (J.bound _ m).trans_le (e.shape.le _ le_rfl),J.keep⟩,
    fun _ m => m,fun _ m => R _ (Finset.mem_union_right _ m)⟩
  intro j l m
  interval_cases j
  · exact response_bot hreg e H (Z m)
  · exact T _ _ H (fun _ m => Y (Finset.mem_union_left _ m))
  exact (lt_irrefl _ (low _ m)).elim

include hreg in
theorem FixedTest.pred (V : FixedTest n x y b) (e : E n x y)
    (D : FiniteFloor (o) q) (U : FiniteLayer q t) (w : t ⋖ b) (h : b < y n) :
    FixedTest n x y t ∨ Compresses (Response n x y E E) (y n) q b := by
  classical
  by_cases M : Marked (Response n x y E E) (y n) q t
  · have J : Marked (Response n x y E E) (y n) t t := by
      by_contra K
      obtain ⟨v,g,u,W⟩ := U.exact_image M K
      exact (D.immediate hreg (U.lower g u.le) (W.motion hreg e u (w.lt.trans h))).2 w.lt h
    obtain ⟨A,L,T⟩ := V
    obtain ⟨B,G,R⟩ := J
    let F := insert b (insert t (A ∪ B))
    left
    refine ⟨F,?_,?_⟩
    · intro z m
      simp only [F,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|rfl|m|m
      exacts [h,w.lt.trans h,L _ m,G _ m]
    intro Z f H Y
    have P := T _ _ H (fun _ m => Y (by simp [F,m]))
    exact le_antisymm (w.le_of_lt ((H.mono _ (Y (by simp [F])) _ (Y (by simp [F]))
      w.lt).trans_eq P)) (R _ _ H (fun _ m => Y (by simp [F,m])))
  right
  exact compress_without_mark w.lt h.le (fun z l k =>
    (le_antisymm (w.le_of_lt k) l).symm ▸ M)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FixedTest.immediate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FixedTest.pred
