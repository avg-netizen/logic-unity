import LogicUnity.CrossRepo.JointPinsClosureInsertLast

/-!
# A last input can be pinned at the rigid point

Force the image of the last point above the cut, and compress
the earlier points below it. Reach allows exactly this last image
to be reset. This inserts a new pin when no existing pin is high.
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
open JointPinsSuccInsertInduction (insertAt)

theorem mark_last (k : q < x n)
    (R : Reach q (x n)) (h : x 0 < q) (L : ∀ i < n, x i < q)
    (s : b ⋖ y n) (u : q ≤ b)
    (M : Marked (Response n x y E E) (y n) q b)
    (V : Compresses (Response n x y E E) (y n) q b) :
    ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ (b ∈ F → f b = q) := by
  classical
  obtain ⟨A,D,J⟩ := M
  intro F low
  let W := insert b (A ∪ F)
  have P : b ∈ W := Finset.mem_insert_self _ _
  have Z : F ⊆ W := fun _ m => Finset.mem_insert_of_mem (Finset.mem_union_right _ m)
  obtain ⟨B,f,H,Y,G⟩ := V W (by
    intro z m
    simp only [W,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|m|m
    exacts [s.lt,D _ m,low _ m])
  have g := J _ _ H (fun _ m => Y (by simp [W,m]))
  have l (z) (m : z ∈ F) := s.le_of_lt (low _ m)
  have T : OrderOn F (Function.update f b q) := by
    intro z i r j v
    have d := v.trans_le (l _ j)
    rw [Function.update_of_ne d.ne]
    rcases (l _ j).eq_or_lt with rfl|r'
    · rw [Function.update_self]
      exact G _ (Z i) d
    rw [Function.update_of_ne r'.ne]
    exact H.mono _ (Y (Z i)) _ (Y (Z j)) v
  refine ⟨Function.update f b q,⟨T,?_,?_,?_,?_⟩,fun _ => Function.update_self ..⟩
  · intro z m d
    exact (Function.update_of_ne (d.trans (h.trans_le u)).ne _ _).trans (H.fix _ (Y (Z m)) d)
  · intro i j m
    have j' := j.lt_of_ne fun t => (low _ m).ne (congrArg y t)
    have p := H.pin _ j (Y (Z m))
    have v : y i ≠ b := fun t => (L _ j').not_ge
      (g.trans_eq ((congrArg f t.symm).trans p))
    exact (Function.update_of_ne v _ _).trans p
  · intro z m
    rcases (l _ m).eq_or_lt with rfl|h'
    · rw [Function.update_self]
      exact k
    rw [Function.update_of_ne h'.ne]
    exact H.bound _ (Y (Z m))
  intro r X Y' a m
  have R' : Reach (Function.update f b q b) (f b) := by
    rw [Function.update_self]
    exact R.lower g (H.bound _ (Y P)).le
  apply (top_iff T l m R').mp
  rw [Function.update_idem,Function.update_eq_self]
  exact H.keep _ _ _ a (fun _ j => ⟨Y (Z (m _ j).1),Y (Z (m _ j).2)⟩)

include hreg in
theorem terminal_cases (e : E n x y) (k : q < x n) (g : x n < y n)
    (I : InputRigid (o) q) (R : Reach q (x n)) (U : IterSucc m q (x n))
    (L : ∀ i < n, x i < q) :
    Compresses (Response n x y E E) (y n) q (y n) ∨
    ∃ b, q < b ∧ b ⋖ y n ∧ 0 < n ∧ E (n+1) (insertAt n q x) (insertAt n b y) := by
  classical
  rcases end_compress hreg e g I R U with D|⟨b,s,M,V,W⟩
  · exact .inl D
  have j : 0 < n := by
    by_contra! d
    obtain rfl := Nat.eq_zero_of_le_zero d
    exact finite_end_unmarked e g U ⟨{q},by simpa using k.trans g,fun _ _ H Z =>
      (H.fix _ (Z (Finset.mem_singleton_self q)) k).ge⟩
  exact .inr ⟨b,W.1,s,j,insert_last e j k L W.1.le s.lt
    (mark_last k R (L _ j) L s W.1.le M V)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.terminal_cases
