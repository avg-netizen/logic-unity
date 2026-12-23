import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

namespace LogicUnity.CrossRepo.DotRecoverFullPriority
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A comparison rule on independent support-coordinate windows.
Its order may be unknown, but it depends only on the signs of
corresponding coordinate comparisons. -/
structure SignOrder (ι : Type) where
  lt : (ι→ℚ)→(ι→ℚ)→Prop
  irrefl : ∀ x,¬lt x x
  trans : ∀ {x y z},lt x y→lt y z→lt x z
  total : ∀ x y,x≠y→lt x y∨lt y x
  sign : ∀ {x y x' y'},(∀ i,(x i<y i↔x' i<y' i) ∧ (y i<x i↔y' i<x' i)) →
    (lt x y↔lt x' y')
  monotone : ∀ {x y},(∀ i,x i≤y i)→(∃ i,x i<y i)→lt x y

namespace SignOrder
variable (S : SignOrder ι)
def spike (i : ι) : ι→ℚ := fun j=>if j=i then 1 else 0
def beats (i j : ι) : Prop := S.lt (spike j) (spike i)

theorem spike_inj : Function.Injective (spike (ι:=ι)) := by
  intro i j E
  by_contra H
  have T := congrFun E i
  simp [spike,H] at T

theorem beats_total {i j : ι} (H : i≠j) : S.beats i j ∨ S.beats j i := by
  exact (S.total (spike i) (spike j) (fun E=>H (spike_inj E))).symm

theorem beats_trans {i j k : ι} (H : S.beats i j) (G : S.beats j k) : S.beats i k :=
  S.trans G H

theorem beats_irrefl (i : ι) : ¬S.beats i i := S.irrefl _

/-- The comparison of two tuples with one improving and one
worsening coordinate establishes the priority between them. -/
theorem two_coord {x y : ι→ℚ} {i j : ι}
    (I : x i<y i) (J : y j<x j) (O : ∀ k,k≠i→k≠j→x k=y k) :
    S.lt x y↔S.beats i j := by
  have N : i≠j := fun E=>by subst j;exact I.not_gt J
  apply S.sign
  intro k
  rcases eq_or_ne k i with rfl|K
  · simp [spike,N,I,I.not_gt]
  rcases eq_or_ne k j with rfl|L
  · simp [spike,N.symm,J,J.not_gt]
  · simp [spike,K,L,O k K L]

def losses (x y : ι→ℚ) : Finset ι :=
  Finset.univ.filter (fun j=>y j<x j)

theorem losses_mem {x y : ι→ℚ} {j : ι} :
    j∈losses x y↔y j<x j := by simp [losses]

/-- One improving coordinate which has priority over every loss
decides the comparison, regardless of how many other coordinates
vary. This proves lexicographic priority rather than assuming a
particular left-to-right or right-to-left order. -/
theorem priority_wins {x y : ι→ℚ} {i : ι}
    (I : x i<y i) (H : ∀ j∈losses x y,S.beats i j) :
    S.lt x y := by
  let P (n : ℕ) := ∀ (x y : ι→ℚ) (i : ι), (losses x y).card=n →
    x i<y i → (∀ j∈losses x y,S.beats i j) → S.lt x y
  have Main : ∀ n,P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n IH =>
      intro x y i E I H
      by_cases Z : losses x y=∅
      · apply S.monotone _ ⟨i,I⟩
        intro j
        by_contra! N
        have M := losses_mem.mpr N
        rw [Z] at M
        exact Finset.notMem_empty j M
      · obtain ⟨j,J⟩ := Finset.nonempty_iff_ne_empty.mpr Z
        have Jlt := losses_mem.mp J
        have IJ : i≠j := fun E=>by subst j;exact I.not_gt Jlt
        let mid : ι→ℚ := fun k=>if k=i then (x i+y i)/2 else if k=j then y j else x k
        have Left : x i<mid i := by simp [mid]; linarith
        have Right : mid i<y i := by simp [mid]; linarith
        have Jmid : mid j=y j := by simp [mid,IJ.symm]
        have A : S.lt x mid := (S.two_coord Left (by rw [Jmid];exact Jlt) (by
          intro k K L
          simp [mid,K,L])).mpr (H j J)
        have Loss : losses mid y = (losses x y).erase j := by
          ext k
          simp only [losses_mem,Finset.mem_erase]
          rcases eq_or_ne k i with rfl|K
          · simp [Right.not_gt,I.not_gt,IJ]
          rcases eq_or_ne k j with rfl|L
          · simp [Jmid]
          · simp [mid,K,L]
        have Smaller : (losses mid y).card<n := by
          rw [Loss,Finset.card_erase_of_mem J,E]
          have Pos : 0<(losses x y).card := Finset.card_pos.mpr ⟨j,J⟩
          omega
        have Q : S.lt mid y := IH _ Smaller mid y i rfl Right (by
          intro k K
          apply H k
          rw [Loss] at K
          exact (Finset.mem_erase.mp K).2)
        exact S.trans A Q
  exact Main _ x y i rfl I H

/-- The maximal differing priority coordinate is a complete
comparison rule for independent windows. -/
theorem priority_exact {x y : ι→ℚ} {i : ι} (N : x i≠y i)
    (H : ∀ j,x j≠y j→j≠i→S.beats i j) :
    S.lt x y↔x i<y i := by
  constructor
  · intro A
    rcases lt_or_gt_of_ne N with L|L
    · exact L
    · have B := S.priority_wins L (by
        intro j J
        have T := losses_mem.mp J
        exact H j T.ne (fun E=>by subst j;exact L.not_gt T))
      exact (S.irrefl x (S.trans A B)).elim
  · intro L
    apply S.priority_wins L
    intro j J
    have T := losses_mem.mp J
    exact H j T.ne' (fun E=>by subst j;exact L.not_gt T)

#print axioms beats_total
#print axioms beats_trans
#print axioms priority_wins
#print axioms priority_exact
end SignOrder
end LogicUnity.CrossRepo.DotRecoverFullPriority
