import LogicUnity.CrossRepo.JointPinsClosureRootResponse

/-!
# Resetting the whole finite layer under a rooted copy

The three positions of a finite coordinate in a higher row, as
a proper input, as a moved source or as the terminal source,
together with the finite-roof classification exhaust the cases.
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


open JointPinsSuccInsertInduction (CanSlideUp)
variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ} {r : Ω}

include hreg in
theorem RootMap.keep_finite (B : RootMap q a r F f) (D : LongRigid (o) q)
    (J : ∀ v < a, RootReset q v)
    (e : E n x y) (M : On F n x y) (v : ¬NearLayer q (y n))
    (j : i < n) (U : FiniteLayer q (y i)) :
    E n (tailReset q f ∘ x) (tailReset q f ∘ y) := by
  classical
  obtain ⟨s,k,P,L,N⟩ := D.anchor hreg e j U v
  have K {r} (d : r ≤ n) := anchor_unmoved k L N d
  have t : ¬NearLayer q (x n) := by
    have b := (P.le.trans_eq L.symm).trans_lt (e.shape.left _ _ k le_rfl)
    intro h
    exact v ((K le_rfl (h.resolve_left b.not_gt)) ▸ h)
  have W := B.copy.keep _ _ _ N (by
    intro r h
    by_cases d : r = s
    · simp [d,B.root]
    rw [Function.update_of_ne d,Function.update_of_ne d]
    exact M _ h)
  let X := f ∘ Function.update x s q
  let Y := f ∘ Function.update y s q
  have Y' : Y n = f (y n) := by simp [Y,k.ne']
  have X' : X n = f (x n) := by simp [X,k.ne']
  have l := Y'.trans_lt (B.copy.bound _ (M _ le_rfl).2)
  have H := RootReset.finite hreg D W k (by simp [B.fixed]) (by simp [B.fixed])
    (J _ ((W.shape.le _ le_rfl).trans_lt l))
  refine H.exchange (image_shape e.shape B.mono M) ((tail_far t).trans X'.symm)
    ((tail_far v).trans Y'.symm) ?_ ?_
  · rcases Nat.eq_zero_or_pos s with rfl|z
    · right
      have C' : FiniteLayer q (x 0) := L.symm ▸ P
      simp [B.fixed,tail_in C',C']
    have b := N.shape.left 0 _ z k.le
    rw [Function.update_of_ne z.ne,Function.update_self] at b
    exact .inl (by simp [tail_before b,z.ne])
  intro b u
  by_cases d : FiniteLayer q (y b)
  · right
    have Z := K u.le (D.pass hreg e u d)
    simp only [Function.comp_apply,Z,tail_in d,true_and]
    exact d
  have a : b ≠ s := fun h => d (h.symm ▸ P)
  have r : ¬FiniteLayer q (x b) := fun r => d ((K u.le r) ▸ r)
  left
  simp [tail_out r,tail_out d,a]

include hreg in
theorem root_reset (D : LongRigid (o) q) (A : CanSlideUp c p) (w : q ⋖ p) (a : Ω) :
    RootReset q a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro r F f B
    refine ⟨B.mono,?_,fun _ => B.bound,?_⟩
    · intro z m l
      by_cases h : FiniteLayer q z
      · exact tail_in h
      exact (tail_out h).trans (B.copy.fix _ m l)
    intro n x y e M
    by_cases h : NearLayer q (y n)
    · exact B.keep_near hreg D A w e M h
    by_cases Y : ∃ i < n, FiniteLayer q (y i)
    · obtain ⟨i,j,U⟩ := Y
      exact B.keep_finite hreg D ih e M h j U
    push Not at Y
    by_cases X : ∃ i < n, FiniteLayer q (x i)
    · obtain ⟨i,j,U⟩ := X
      exact B.keep_moving hreg D e M h Y j U
    push Not at X
    exact B.keep_last hreg D e M h Y X

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.root_reset
