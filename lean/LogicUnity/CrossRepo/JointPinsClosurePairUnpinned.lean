import LogicUnity.CrossRepo.JointPinsClosurePairDrop

/-!
# Preservation when neither boundary point is a proper input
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
variable {s' z' y' : Ω}

variable (D : PairDrop F f j k r s')
include D

omit [WellFoundedLT Ω] in
theorem PairDrop.limits (h : j ≤ l) (t : l ≤ k) :
    r ≤ f l ∧ f l ≤ l := by
  rcases h.eq_or_lt with rfl|h
  · rw [D.one]
    exact ⟨le_rfl,D.lt.le⟩
  have K := le_antisymm t (le_of_not_gt (D.top.2 h))
  rw [K,D.two]
  exact ⟨D.bot.le,(le_of_not_gt (D.bot.2 D.lt) : s' ≤ j).trans D.top.le⟩

theorem PairDrop.rise (R : Reach r s') (h : j ≤ a) (p : a ≤ b) (t : b ≤ k) :
    Reach (f a) (f b) := by
  rcases p.eq_or_lt with rfl|p
  · exact JointPinsCoreHardWalls.reach_refl _
  have A := le_antisymm (D.top.le_of_lt (p.trans_le t)) h
  have B := le_antisymm t (le_of_not_gt (D.top.2 (h.trans_lt p)))
  rwa [A,B,D.one,D.two]

theorem PairDrop.unpinned (L : LiftableRoof u j) (U : Reach u k)
    (V : Reach j k) (R : Reach r s') (g : u ≤ r)
    (e : E n x y) (m : On F n x y) (b : y n ≤ k)
    (A : ∀ i < n, y i < j) : E n (f ∘ x) (f ∘ y) := by
  classical
  have H := image_shape e.shape D.order m
  have Q (B : At n x y (f (x n)) (f (y n))) : E n (f ∘ x) (f ∘ y) := by
    apply E.congr B
    · intro i h
      rcases h.eq_or_lt with rfl|h
      · exact Function.update_self ..
      rw [Function.update_of_ne h.ne]
      exact (D.fix _ (m _ h.le).1 ((e.shape.le _ h.le).trans_lt (A _ h))).symm
    intro i h
    rcases h.eq_or_lt with rfl|h
    · exact Function.update_self ..
    rw [Function.update_of_ne h.ne]
    exact (D.fix _ (m _ h.le).2 (A _ h)).symm
  have X := e.shape.le _ le_rfl
  rcases lt_or_ge (y n) j with T|T
  · apply Q
    rw [D.fix _ (m _ le_rfl).1 (X.trans_lt T),D.fix _ (m _ le_rfl).2 T]
    exact At.source e
  have Z := D.limits T b
  rcases lt_or_ge (x n) j with K|K
  · apply Q
    have Y := D.fix _ (m _ le_rfl).1 K
    exact e.weaken Y.ge (H.le _ le_rfl) Z.2
      (fun _ i => (D.small _ (m _ i.le).2 (A _ i)).trans_le Z.1) (.inr Y)
  have P (l : ∀ i < n, x i = y i) : E n (f ∘ x) (f ∘ y) := by
    have rf : Reach ((f ∘ x) n) (f (y n)) := D.rise R K X b
    refine ((E.refl H.left).lift rf).congr (fun _ _ => rfl) ?_
    intro i h
    rcases h.eq_or_lt with rfl|h
    · exact Function.update_self ..
    rw [Function.update_of_ne h.ne]
    exact congrArg f (l _ h)
  rcases (Nat.zero_le n).eq_or_lt with l|l
  · exact P (by omega)
  by_cases B : ∃ i < n, u ≤ y i
  · obtain ⟨i,h,t⟩ := B
    have M := shorten_terminal e l (V.lower T b) K A le_rfl le_rfl T
    have E' := L.proper _ _ _ M (Function.update_self ..) i h
      (by rwa [Function.update_of_ne h.ne])
    apply P
    intro z p
    simpa [p.ne] using E' _ p.le
  push Not at B
  exact Q (shorten_terminal e l (U.lower (L.lt.le.trans T) b) (L.lt.le.trans K)
    B (g.trans (D.limits K (X.trans b)).1) (H.le _ le_rfl) Z.2)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PairDrop.limits
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PairDrop.rise
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PairDrop.unpinned
