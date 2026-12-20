import LogicUnity.CrossRepo.JointPinsClosureThree

/-!
# Forcing an exact value at the last roof of a row

A finite positive test can force the largest roof of a fixed
row to stay put. The row bounds the image from above. To bound
it from below, use a finite obstruction at the next roof. If the
image fell below the old roof one could compose with the old
response and pass the obstructing test.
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

structure LastRoof (n : ℕ) (x y : ℕ → Ω) : Prop where
  row : E n x y
  gap : x n < y n
  last : ∀ b, y n < b → ¬E n x (Function.update y n b)

def EndsFixed (n : ℕ) (x y : ℕ → Ω) (f : Ω → Ω) :=
  (∀ i ≤ n, f (x i) = x i) ∧ ∀ i < n, f (y i) = y i

theorem LastRoof.upper (H : LastRoof n x y) (G : PosCopy a d F f)
    (m : On F n x y) (J : EndsFixed n x y f) : f (y n) ≤ y n := by
  refine le_of_not_gt fun u => H.last _ u ?_
  refine (G.keep _ _ _ H.row m).congr J.1 ?_
  intro i j
  rcases j.eq_or_lt with rfl|j
  · simp
  rw [Function.update_of_ne j.ne]
  exact J.2 i j

theorem LastRoof.lower (H : LastRoof n x y) (w : y n ⋖ t) :
    ∃ A : Finset Ω, (∀ r ∈ A, r ≤ y n) ∧ y n ∈ A ∧
    ∀ a d f, PosCopy a d A f → x 0 ≤ d → EndsFixed n x y f → y n ≤ f (y n) := by
  classical
  by_contra! L
  have E0 := H.row.shape
  refine H.last _ w.lt (unfold_E.mpr ⟨⟨E0.left,?_,?_⟩,?_⟩)
  · intro i j r l
    rw [Function.update_of_ne (r.trans_le l).ne]
    rcases l.eq_or_lt with rfl|l
    · rw [Function.update_self]
      exact (E0.right _ _ r le_rfl).trans w.lt
    rw [Function.update_of_ne l.ne]
    exact E0.right _ _ r l.le
  · intro i j
    rcases j.eq_or_lt with rfl|j
    · rw [Function.update_self]; exact H.gap.le.trans w.le
    rw [Function.update_of_ne j.ne]; exact E0.le _ j.le
  intro F low
  rw [Function.update_self] at low
  let A := insert (y n) F
  have V : F ⊆ A := Finset.subset_insert _ _
  have Q : y n ∈ A := Finset.mem_insert_self _ _
  have B (r) (m : r ∈ A) : r ≤ y n := by
    rcases Finset.mem_insert.mp m with rfl|h
    exacts [le_rfl,w.le_of_lt (low _ h)]
  obtain ⟨a,d,f,G,U,J,h⟩ := L A B Q
  have b (z) (m : z ∈ A) : f z < y n := by
    rcases (B z m).eq_or_lt with rfl|l
    · exact h
    exact (G.mono _ m _ Q l).trans h
  have m (r) (i : r ∈ F) : f r ∈ F.image f := Finset.mem_image_of_mem f i
  obtain ⟨g,R⟩ := H.row.respond (F.image f) (by
    intro v k
    obtain ⟨z,j,rfl⟩ := Finset.mem_image.mp k
    exact b _ (V j))
  refine ⟨g ∘ f,fun _ i _ j k => R.mono _ (m _ i) _ (m _ j)
    (G.mono _ (V i) _ (V j) k),?_,?_,fun _ i => R.bound _ (m _ i),?_⟩
  · intro z i l
    have e := G.fix z (V i) (l.trans_le U)
    exact (R.fix _ (m _ i) (e.trans_lt l)).trans e
  · intro i j k
    rcases j.eq_or_lt with rfl|j
    · rw [Function.update_self] at k
      exact (lt_irrefl _ (low _ k)).elim
    rw [Function.update_of_ne j.ne] at k ⊢
    have Y := J.2 _ j
    have v := m _ k
    rw [Y] at v
    exact (congrArg g Y).trans (R.pin _ j.le v)
  intro m' X Y e z
  exact R.keep _ _ _ ((G.restrict V).keep _ _ _ e z)
    (fun _ j => ⟨m _ (z _ j).1,m _ (z _ j).2⟩)

theorem LastRoof.test [NoMaxOrder Ω] (H : LastRoof n x y) :
    ∃ A : Finset Ω, (∀ r ∈ A, r ≤ y n) ∧ y n ∈ A ∧
    ∀ a d f, PosCopy a d A f → x 0 ≤ d → EndsFixed n x y f → f (y n) = y n := by
  classical
  obtain ⟨t,w⟩ := exists_covBy_of_noMaxOrder (y n)
  obtain ⟨A,L,Q,K⟩ := H.lower w
  let D := Finset.range (n+1)
  let B := A ∪ (D.image x ∪ D.image y)
  have s : A ⊆ B := fun _ m => by simp [B,m]
  have m : On B n x y := by
    intro i j
    have u : i ∈ D := Finset.mem_range.mpr (Nat.lt_succ_of_le j)
    exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ u)),
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ u))⟩
  refine ⟨B,?_,s Q,fun _ _ _ G U J => le_antisymm (H.upper G m J)
    (K _ _ _ (G.restrict s) U J)⟩
  have yb (i) (h : i ∈ D) : y i ≤ y n := by
    rcases (Nat.le_of_lt_succ (Finset.mem_range.mp h)).eq_or_lt with rfl|l
    exacts [le_rfl,(H.row.shape.right _ _ l le_rfl).le]
  intro r i
  rcases Finset.mem_union.mp i with l|l
  · exact L _ l
  rcases Finset.mem_union.mp l with j|j
  · obtain ⟨v,u,rfl⟩ := Finset.mem_image.mp j
    exact (H.row.shape.le _ (Nat.le_of_lt_succ (Finset.mem_range.mp u))).trans (yb _ u)
  obtain ⟨v,u,rfl⟩ := Finset.mem_image.mp j
  exact yb _ u

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LastRoof.test
