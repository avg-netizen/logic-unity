import LogicUnity.CrossRepo.RoadCrossRootWqoGapCone
import LogicUnity.CrossRepo.RoadCrossRootWqoGapBranch
import Mathlib.Data.ENat.Basic
set_option autoImplicit false
open LogicUnity.CrossRepo.RoadCrossRoot
/-- The statement written out, without the names of the project. Row 2 is the root; `e` is the depth of a row in preorder, `l` the label of the edge to its parent. -/
theorem plain (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → ℕ∞) (n : ℕ → ℕ)
    (root : ∀ t i, 3 ≤ i → i ≤ n t → e t 2 < e t i) (one : ∀ t i, 2 ≤ i → i+1 ≤ n t → e t (i+1) ≤ e t i+1) :
    ∃ (s t : ℕ) (f : ℕ → ℕ), s < t ∧ f 2 = 2 ∧ (∀ i j, 2 ≤ i → i < j → j ≤ n s → f i < f j) ∧ (∀ i, 2 ≤ i → i ≤ n s → f i ≤ n t) ∧
      (∀ i, 3 ≤ i → i ≤ n s → l s i ≤ l t (f i)) ∧
      ∀ z i, 2 ≤ z → i ≤ n s → (z < i ∧ e s i = e s z+1 ∧ ∀ r, z < r → r ≤ i → e s z < e s r) →
        (f z < f i ∧ ∀ r, f z < r → r ≤ f i → e t (f z) < e t r) ∧
        ∀ r, f z < r → (r < f i ∧ ∀ q, r < q → q ≤ f i → e t r < e t q) → l s i ≤ l t r := by
  obtain ⟨s,t,f,h,M⟩ := WqoGap.gap_thm e l n fun t => ⟨root t,one t⟩
  exact ⟨s,t,f,h,M.two,M.mono,M.le,M.num,fun z i a b P => ⟨M.anc z i a b P,M.gap z i a b P⟩⟩
#print axioms plain
#print axioms WqoGap.names_wqo
#print axioms WqoGap.gs_wq
#print WellQuasiOrdered
