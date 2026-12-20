import LogicUnity.CrossRepo.JointPinsClosureTestedCap

/-!
# Shifting a tested interval back into place

Changed proper coordinates need only map above the start.
Their copies have upper source above the cut, so the
induction hypothesis still supplies a fixing response.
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

structure TestedCopy (d b t a : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop where
  copy : PosCopy a d F f
  root : d ∈ F
  high : b ∈ F
  floor : d ≤ f d
  raised : b ≤ f b
  ceiling : f b ≤ t

def ThroughCut (d b t c : Ω) :=
  ∀ n (x y : ℕ → Ω), E n x y → y n < c → b < y n →
    ∀ i < n, d ≤ y i → y i ≤ t → FixThrough b n x y

theorem TestedCopy.above (K : TestedCopy d b t a F f) (A : ThroughCut d b t a)
    (e : E n x y) (m : On F n x y) (h : b < x n)
    (D : ∀ i < n, (f (x i) ≠ x i ∧ x i ≤ b) ∨ (f (y i) ≠ y i ∧ y i ≤ b) → x i = y i) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have k := h.trans_le (e.shape.le _ le_rfl)
  have W := K.copy.keep _ _ _ e m
  have u := K.copy.bound _ (m _ le_rfl).2
  have M := restore_order K.copy.mono K.high K.raised
  have V (z) (j : z ∈ F) (r : f z ≠ z) (l : z ≤ b) : d ≤ f z ∧ f z ≤ t := by
    have g := le_of_not_gt fun h => r (K.copy.fix _ j h)
    have v : f d ≤ f z := g.eq_or_lt.elim
      (fun h => (congrArg f h).le) (fun h => (K.copy.mono _ K.root _ j h).le)
    refine ⟨K.floor.trans v,?_⟩
    rcases l.eq_or_lt with h|h
    exacts [(congrArg f h).le.trans K.ceiling,(K.copy.mono _ j _ K.high h).le.trans K.ceiling]
  have same (z) (_ : z ∈ F) (m : ¬(f z ≠ z ∧ z ≤ b)) :
      restoreThrough b f z = f z := by
    by_cases d : z ≤ b
    · have g : f z = z := not_ne_iff.mp fun r => m ⟨r,d⟩
      exact (show restoreThrough b f z = z from if_pos d).trans g.symm
    exact if_neg d
  by_cases B : ∃ i < n, f (x i) ≠ x i ∧ x i ≤ b
  · obtain ⟨i,j,r,w⟩ := B
    have X := D _ j (.inl ⟨r,w⟩)
    obtain ⟨l,B⟩ := V _ (m _ j.le).1 r w
    rw [X] at l B
    refine unfold_E.mpr ⟨image_shape e.shape M m,?_⟩
    intro G low
    have y' : (restoreThrough b f ∘ y) n = f (y n) := if_neg k.not_ge
    rw [y'] at low
    have r' := K.raised.trans_lt (K.copy.mono _ K.high _ (m _ le_rfl).2 k)
    obtain ⟨g,H,K⟩ := A _ _ _ W u r' _ j l B G low
    refine ⟨g,H.mono,?_,?_,?_,H.keep⟩
    · intro z m' r
      change z < restoreThrough b f (x 0) at r
      by_cases s : x 0 ≤ b
      · rw [show restoreThrough b f (x 0) = x 0 from if_pos s] at r
        exact K _ m' (r.le.trans s)
      exact H.fix z m' (by simpa [restoreThrough,s] using r)
    · intro s l p
      have s' : s < n := l.lt_of_ne (by
        intro j
        subst s
        rw [y'] at p
        exact (lt_irrefl _) (low _ p))
      change restoreThrough b f (y s) ∈ G at p
      change g (restoreThrough b f (y s)) = restoreThrough b f (x s)
      by_cases I : (f (x s) ≠ x s ∧ x s ≤ b) ∨ (f (y s) ≠ y s ∧ y s ≤ b)
      · have Y := D _ s' I
        have d : y s ≤ b := I.elim (fun r => Y.ge.trans r.2) And.right
        rw [Y]
        rw [show restoreThrough b f (y s) = y s from if_pos d] at p ⊢
        exact K _ p d
      have e' := same _ (m _ l).2 (fun j => I (.inr j))
      rw [e'] at p ⊢
      exact (H.pin _ l p).trans (same _ (m _ l).1 (fun j => I (.inl j))).symm
    change ∀ z ∈ G, g z < restoreThrough b f (x n)
    rw [show restoreThrough b f (x n) = f (x n) from if_neg h.not_ge]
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

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedCopy.above

