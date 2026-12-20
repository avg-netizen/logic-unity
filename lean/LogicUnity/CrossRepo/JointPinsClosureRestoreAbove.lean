import LogicUnity.CrossRepo.JointPinsClosureGuardedLaw

/-!
# Restoring an interval under any high source

A lower proper coordinate that previously changed can witness
alignment of the copied row, even when its image remains inside
the interval. Only the terminal source has to stay above the cut.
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


variable {F : Finset Ω} {f : Ω → Ω}

def AlignAbove (q a t c : Ω) :=
  ∀ n (x y : ℕ → Ω), E n x y → a < x n → y n < c →
    ∀ i < n, q < y i → y i ≤ t → ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, z ≤ a → f z = z

def FixedBetween (q a c : Ω) :=
  ∀ n (x y : ℕ → Ω), E n x y → a < x n → y n < c →
    ∀ i < n, q < x i → x i ≤ a → x i = y i

theorem restore_above (A : AlignAbove q a t c)
    (e : E n x y) (m : On F n x y)
    (W : E n (f ∘ x) (f ∘ y)) (u : f (y n) < c) (h : a < x n) (v : a < f (x n))
    (M : OrderOn F (restoreThrough a f))
    (Z : ∀ z ∈ F, z ≤ q → f z = z)
    (V : ∀ z ∈ F, q < z → z ≤ a → q < f z ∧ f z ≤ t)
    (D : ∀ i < n, (q < x i ∧ x i ≤ a) ∨ (q < y i ∧ y i ≤ a) → x i = y i) :
    E n (restoreThrough a f ∘ x) (restoreThrough a f ∘ y) := by
  classical
  have k := h.trans_le (e.shape.le _ le_rfl)
  have same (z) (j : z ∈ F) (b : ¬(q < z ∧ z ≤ a)) :
      restoreThrough a f z = f z := by
    by_cases d : z ≤ a
    · have g := Z z j (le_of_not_gt fun r => b ⟨r,d⟩)
      exact (show restoreThrough a f z = z from if_pos d).trans g.symm
    exact if_neg d
  by_cases B : ∃ i < n, q < x i ∧ x i ≤ a
  · obtain ⟨i,j,r,w⟩ := B
    have X := D _ j (.inl ⟨r,w⟩)
    obtain ⟨l,b⟩ := V _ (m _ j.le).1 r w
    rw [X] at l b
    refine unfold_E.mpr ⟨image_shape e.shape M m,?_⟩
    intro G low
    have y' : (restoreThrough a f ∘ y) n = f (y n) := if_neg k.not_ge
    rw [y'] at low
    obtain ⟨g,H,K⟩ := A _ _ _ W v u _ j l b G low
    refine ⟨g,H.mono,?_,?_,?_,H.keep⟩
    · intro z m' r
      change z < restoreThrough a f (x 0) at r
      by_cases s : x 0 ≤ a
      · rw [show restoreThrough a f (x 0) = x 0 from if_pos s] at r
        exact K _ m' (r.le.trans s)
      exact H.fix z m' (by simpa [restoreThrough,s] using r)
    · intro s l p
      have s' : s < n := l.lt_of_ne (by
        intro j
        subst s
        rw [y'] at p
        exact (lt_irrefl _) (low _ p))
      change restoreThrough a f (y s) ∈ G at p
      change g (restoreThrough a f (y s)) = restoreThrough a f (x s)
      by_cases I : (q < x s ∧ x s ≤ a) ∨ (q < y s ∧ y s ≤ a)
      · have Y := D _ s' I
        have d : y s ≤ a := I.elim (fun r => Y.ge.trans r.2) And.right
        rw [Y]
        rw [show restoreThrough a f (y s) = y s from if_pos d] at p ⊢
        exact K _ p d
      have e' := same _ (m _ l).2 (fun j => I (.inr j))
      rw [e'] at p ⊢
      exact (H.pin _ l p).trans (same _ (m _ l).1 (fun j => I (.inl j))).symm
    change ∀ z ∈ G, g z < restoreThrough a f (x n)
    rw [show restoreThrough a f (x n) = f (x n) from if_neg h.not_ge]
    exact H.bound
  refine W.congr ?_ ?_
  · intro i j
    apply Eq.symm
    apply same _ (m _ j).1
    intro z
    exact B ⟨i,j.lt_of_ne (fun r => h.not_ge (r ▸ z.2)),z⟩
  intro i j
  apply Eq.symm
  apply same _ (m _ j).2
  intro z
  have j' := j.lt_of_ne (fun r => k.not_ge (r ▸ z.2))
  exact B ⟨i,j',(D _ j' (.inr z)).symm ▸ z⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.restore_above
