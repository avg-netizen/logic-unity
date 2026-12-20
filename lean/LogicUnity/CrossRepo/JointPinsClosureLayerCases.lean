import LogicUnity.CrossRepo.JointPinsClosureMotionLow

/-!
# Classification of rows ending in the finite interval

If a proper input reaches the interval, either the whole row is
fixed or its only movement before the roof is the very last pair.
In the latter case every preceding pair is fixed below the cut.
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


open JointPinsFiniteGapRigidity
open JointPinsSuccInsertInduction (CanSlideUp)
variable {i j : ℕ}

omit [WellFoundedLT Ω] in
theorem FiniteLayer.suffix (K : FiniteLayer q b) (l : q ≤ d) (g : d ≤ b) : FiniteLayer d b := by
  obtain ⟨m,J⟩ := K
  induction m generalizing b with
  | zero =>
    obtain rfl := iterSucc_zero.mp J
    rw [le_antisymm g l]
    exact FiniteLayer.base _
  | succ m ih =>
    rcases g.eq_or_lt with rfl|g
    · exact FiniteLayer.base _
    obtain ⟨r,h,s⟩ := J
    exact (ih (s.le_of_lt g) h).next s

structure MovingTail (q : Ω) (n : ℕ) (x y : ℕ → Ω) (i : ℕ) : Prop where
  index : i < n
  last : i+1 = n
  step : y i ⋖ y n
  source : FiniteLayer q (x i)
  input : FiniteLayer q (y i)
  moves : x i < y i
  low : ∀ j < i, x j = y j ∧ x j < q
  bottom : Motion (o) (y n) q (y i)

include hreg in
theorem layer_cases (A : CanSlideUp a p) (w : q ⋖ p)
    (D : LongRigid (o) q) (e : E n x y) (v : FiniteLayer q (y n)) :
    (∀ i < n, y i < q) ∨ (∀ i ≤ n, x i = y i) ∨ ∃ i, MovingTail hreg q n x y i := by
  by_cases L : ∀ i < n, y i < q
  · exact .inl L
  push Not at L
  obtain ⟨i,j,g⟩ := L
  have K := v.lower g (e.shape.right _ _ j le_rfl).le
  right
  by_cases U : ∃ r < n, FiniteLayer q (y r) ∧ x r < y r
  · obtain ⟨r,h,V,k⟩ := U
    have P := D.pass hreg e h V
    obtain ⟨m,J⟩ := P
    obtain ⟨W,M,_,B⟩ := finite_motion hreg e h k D.1 (D.2 _ ⟨m,J⟩) J
    have T : r+1 = n := le_antisymm h (le_of_not_gt fun l =>
      W.2 (e.shape.right _ _ (Nat.lt_succ_self r) l.le) (e.shape.right _ _ l le_rfl))
    refine .inr ⟨r,h,T,W,⟨m,J⟩,V,k,?_,M⟩
    intro s t
    have l : y s < q := lt_of_not_ge fun z => (B s t).not_ge
      (D.pass hreg e (t.trans h) (V.lower z (e.shape.right _ _ t h.le).le)).le
    exact ⟨slide_before_finite hreg A w D e h V t l,B s t⟩
  have Z (r) (d : r < n) (m : q ≤ y r) : x r = y r :=
    (e.shape.le _ d.le).eq_or_lt.resolve_right fun k =>
      U ⟨r,d,v.lower m (e.shape.right _ _ d le_rfl).le,k⟩
  have t := Z _ j g
  have b := t.ge.trans_lt (e.shape.left _ _ j le_rfl)
  have R := (v.lower (g.trans b.le) (e.shape.le _ le_rfl)).suffix g b.le
  left
  intro r h
  rcases h.eq_or_lt with rfl|h
  · exact marked_finite e (anchor_mark e j t rfl) le_rfl R
  rcases lt_or_ge (y r) q with k|k
  · have u : r < i := lt_of_not_ge fun d => k.not_ge (g.trans
      (d.eq_or_lt.elim (fun e => (congrArg y e).le) (fun d => (e.shape.right _ _ d h.le).le)))
    exact slide_before_finite hreg A w D e j K u k
  exact Z r h k

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.layer_cases
