import Mathlib.Order.WellFoundedSet
import LogicUnity.CrossRepo.ReflectionFirstWaveCharts

/-! An actual WQO for the word codes of the first-wave fragment.
Zero is a free point; n>0 is a complete active interval with n
passive interior pins. Cross-sort matching is forbidden. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstWaveCoverings

def TokenLE (a b : ℕ) : Prop := (a=0 ↔ b=0) ∧ a≤b

instance (a b : ℕ) : Decidable (TokenLE a b) := by unfold TokenLE; infer_instance

instance : IsPreorder ℕ TokenLE where
  refl _ := ⟨Iff.rfl,le_rfl⟩
  trans _ _ _ h h' := ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem token_wqo : WellQuasiOrdered TokenLE := by
  intro f
  by_cases z : ∀ n, ∃ m, n≤m ∧ f m=0
  · obtain ⟨i,_,hi⟩ := z 0
    obtain ⟨j,hij,hj⟩ := z (i+1)
    exact ⟨i,j,by omega,by simp [TokenLE,hi,hj]⟩
  · push Not at z
    obtain ⟨n,h⟩ := z
    obtain ⟨i,j,hij,hf⟩ := wellQuasiOrdered_le (fun m : ℕ => f (m+n))
    have hi : f (i+n) ≠ 0 := h _ (by omega)
    have hj : f (j+n) ≠ 0 := h _ (by omega)
    exact ⟨i+n,j+n,by omega,by simpa [TokenLE,hi,hj] using hf⟩

abbrev Covers := List.SublistForall₂ TokenLE

theorem fragment_wqo : WellQuasiOrdered Covers := by
  intro f
  have t := Set.partiallyWellOrderedOn_univ_iff.mpr token_wqo
  have ts := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ TokenLE t
  exact ts.exists_lt (f := f) (by simp)

private def scan : List ℕ → List ℕ → Bool
  | _,[] => true
  | [],_::_ => false
  | b::bs,a::as =>
    if TokenLE a b then scan bs as else scan bs (a::as)

abbrev cover (xs ys : List ℕ) : Bool := scan ys xs

private theorem covers_tail {a : ℕ} {xs ys : List ℕ} (h : Covers (a::xs) ys) : Covers xs ys :=
  (_root_.trans (List.tail_sublistForall₂_self (a::xs)) h)

theorem cover_iff (xs ys : List ℕ) : cover xs ys = true ↔ Covers xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => .nil,fun _ => by rw [cover,scan]⟩
    | cons a as =>
      constructor
      · intro h; rw [cover,scan] at h; contradiction
      · intro h; cases h
  | cons b bs ih =>
    cases xs with
    | nil => exact ⟨fun _ => .nil,fun _ => by rw [cover,scan]⟩
    | cons a as =>
      rw [cover,scan]
      by_cases h : TokenLE a b
      · rw [if_pos h,ih]
        constructor
        · exact List.SublistForall₂.cons h
        · intro q
          cases q with
          | cons _ h' => exact h'
          | cons_right h' => exact covers_tail h'
      · rw [if_neg h,ih]
        constructor
        · exact List.SublistForall₂.cons_right
        · intro q
          cases q with
          | cons h' _ => exact (h h').elim
          | cons_right h' => exact h'

example : cover [0,2,0,1] [1,0,4,3,0,1,0] = true := by decide
example : cover [0] [1,2,3] = false := by decide
example : cover [3,0] [2,0,4] = false := by decide

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstWaveCoverings

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstWaveCoverings.token_wqo
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstWaveCoverings.fragment_wqo
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstWaveCoverings.cover_iff
