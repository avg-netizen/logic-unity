import LogicUnity.CrossRepo.JointPinsClosureOpenFixed

/-!
# Complete finite row alternatives for open predecessors

A row with roof in the finite layer either has all its proper inputs
below the base, is the identity, or has a single moving tail.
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

theorem OpenSlide.substitute (D : OpenSlide (o) q p a) (e : E n x y) (j : i < n)
    (U : FiniteLayer q (y i)) (k : x i = y i)
    (P : ∀ s < i, y s < q) :
    E n (Function.update x i q) (Function.update y i q) := by
  have m := U.le.trans_eq k.symm
  refine unfold_E.mpr ⟨⟨update_inc e.shape.left m
    (fun _ t => (e.shape.le _ (t.le.trans j.le)).trans_lt (P _ t)),
    update_inc e.shape.right U.le P,?_⟩,?_⟩
  · intro s h
    by_cases z : s = i
    · simp [z]
    rw [Function.update_of_ne z,Function.update_of_ne z]
    exact e.shape.le _ h
  intro F low
  rw [Function.update_of_ne j.ne'] at low
  obtain ⟨f,H,Z⟩ := D.fixed hreg e j U k F low
  refine ⟨f,H.mono,?_,?_,?_,H.keep⟩
  · intro z b u
    by_cases t : 0 = i
    · subst i
      rw [Function.update_self] at u
      exact H.fix _ b (u.trans_le m)
    rw [Function.update_of_ne t] at u
    exact H.fix _ b u
  · intro s h b
    by_cases z : s = i
    · subst s; simpa using Z
    rw [Function.update_of_ne z] at b ⊢
    rw [Function.update_of_ne z]
    exact H.pin _ h b
  rw [Function.update_of_ne j.ne']
  exact H.bound

theorem OpenSlide.earliest (D : OpenSlide (o) q p a) (e : E n x y) (j : i < n)
    (U : FiniteLayer q (y i)) :
    (∃ s < n, FiniteLayer q (y s) ∧ x s = y s ∧ (∀ t < s, y t < q ∧ x t = y t) ∧
      E n (Function.update x s q) (Function.update y s q)) ∨
    ∃ s, MovingTail hreg q n x y s := by
  classical
  obtain ⟨s,⟨v,l⟩,m⟩ := (@wellFounded_lt ℕ _ _).has_min
    {s | s ≤ i ∧ q ≤ y s} ⟨i,le_rfl,U.le⟩
  have k := v.trans_lt j
  have P : FiniteLayer q (y s) := U.lower l (v.eq_or_lt.elim
    (fun z => (congrArg y z).le) (fun z => (e.shape.right _ _ z j.le).le))
  rcases (e.shape.le _ k.le).eq_or_lt with X|X
  · have H (r) (u : r < s) : y r < q :=
      lt_of_not_ge fun z => m _ ⟨u.le.trans v,z⟩ u
    have E' := D.substitute hreg e k P X H
    refine .inl ⟨s,k,P,X,fun t u => ⟨H _ u,?_⟩,E'⟩
    have L := slide_before D.slide D.step E' u k
      (Function.update_self ..) (Function.update_self ..)
    simpa [u.ne] using L
  exact .inr ⟨s,D.moving hreg e k P X⟩

theorem OpenSlide.layer_cases (D : OpenSlide (o) q p a) (e : E n x y)
    (U : FiniteLayer q (y n)) :
    (∀ i < n, y i < q) ∨ (∀ i ≤ n, x i = y i) ∨ ∃ i, MovingTail hreg q n x y i := by
  classical
  by_cases K : ∀ i < n, y i < q
  · exact .inl K
  push Not at K
  obtain ⟨i,j,h⟩ := K
  rcases D.earliest hreg e j (U.lower h (e.shape.right _ _ j le_rfl).le) with
    ⟨s,r,V,k,G,_⟩|H
  · right
    left
    intro t l
    rcases lt_or_ge t s with z|z
    · exact (G _ z).2
    have J : x s ≤ x t := z.eq_or_lt.elim (fun w => (congrArg x w).le)
      (fun w => (e.shape.left _ _ w l).le)
    have C' : x t ≤ y n := (e.shape.le _ l).trans (l.eq_or_lt.elim
      (fun w => (congrArg y w).le) (fun w => (e.shape.right _ _ w le_rfl).le))
    exact D.after_fixed hreg e r V k l (U.lower ((V.le.trans_eq k.symm).trans J) C')
  exact .inr (.inr H)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenSlide.layer_cases
