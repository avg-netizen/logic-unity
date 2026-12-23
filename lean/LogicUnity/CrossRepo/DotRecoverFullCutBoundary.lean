import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace LogicUnity.CrossRepo.DotRecoverFullCutBoundary

/-- An inhabited, proper downward-closed rational cut that cannot
distinguish points in a complementary gap of a finite parameter set
has its boundary at one of those parameters. No completeness of
the rational line is being assumed. -/
theorem boundary {P : ℚ→Prop} (F : Finset ℚ)
    (Down : ∀ r s,r≤s→P s→P r)
    (Gap : ∀ r s,(∀ c∈F,c<min r s ∨ max r s<c)→(P r↔P s))
    (Some : ∃ r,P r) (NotAll : ∃ r,¬P r) :
    ∃ c∈F,(∀ r,r<c→P r) ∧ (∀ r,c<r→¬P r) := by
  classical
  let B := F.filter (fun c=>¬∃ r,c<r∧P r)
  have NE : B.Nonempty := by
    by_contra! E
    rcases F.eq_empty_or_nonempty with Z|NZ
    · obtain ⟨s,S⟩ := Some
      obtain ⟨r,R⟩ := NotAll
      exact R ((Gap s r (by intro c M;rw [Z] at M;simp at M)).mp S)
    · let b := F.max' NZ
      have M : b∈F := F.max'_mem NZ
      have Ex : ∃ s,b<s∧P s := by
        by_contra! N
        have I : b∈B := Finset.mem_filter.mpr ⟨M,by rintro ⟨s,L,T⟩;exact N s L T⟩
        rw [E] at I
        exact Finset.notMem_empty b I
      obtain ⟨s,L,S⟩ := Ex
      obtain ⟨r,R⟩ := NotAll
      by_cases H : r≤s
      · exact R (Down r s H S)
      · apply R
        apply (Gap s r (fun c C=>Or.inl ?_)).mp S
        have T := F.le_max' c C
        exact T.trans_lt (lt_min L (L.trans (lt_of_not_ge H)))
  let b := B.min' NE
  have M : b∈B := B.min'_mem NE
  have BF : b∈F := (Finset.mem_filter.mp M).1
  have No : ¬∃ r,b<r∧P r := (Finset.mem_filter.mp M).2
  refine ⟨b,BF,?_,fun r R S=>No ⟨r,R,S⟩⟩
  intro r R
  let A := F.filter (·<b)
  rcases A.eq_empty_or_nonempty with Z|NZ
  · obtain ⟨s,S⟩ := Some
    by_cases H : r≤s
    · exact Down _ _ H S
    · apply (Gap s r (fun c C=>Or.inr ?_)).mp S
      have T : b≤c := by
        by_contra! T
        have I : c∈A := Finset.mem_filter.mpr ⟨C,T⟩
        rw [Z] at I
        exact Finset.notMem_empty c I
      exact (max_lt ((lt_of_not_ge H).trans R) R).trans_le T
  · let a := A.max' NZ
    have Q : a∈A := A.max'_mem NZ
    have AF : a∈F := (Finset.mem_filter.mp Q).1
    have AB : a<b := (Finset.mem_filter.mp Q).2
    have AM : a∉B := by intro K;exact AB.not_ge (B.min'_le a K)
    have Ex : ∃ s,a<s∧P s := by
      by_contra! N
      exact AM (Finset.mem_filter.mpr ⟨AF,by rintro ⟨s,S,T⟩;exact N s S T⟩)
    obtain ⟨s,L,S⟩ := Ex
    by_cases H : r≤s
    · exact Down _ _ H S
    · apply (Gap s r (fun c C=>?_)).mp S
      by_cases T : c<b
      · exact Or.inl ((A.le_max' c (Finset.mem_filter.mpr ⟨C,T⟩)).trans_lt
          (lt_min L (L.trans (lt_of_not_ge H))))
      · exact Or.inr ((max_lt ((lt_of_not_ge H).trans R) R).trans_le (le_of_not_gt T))

#print axioms boundary
end LogicUnity.CrossRepo.DotRecoverFullCutBoundary
