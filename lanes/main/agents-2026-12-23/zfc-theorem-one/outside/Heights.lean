import TheoremOne

/-! Not part of our library (needs outside modules). As `one_tape`, with the height of the tree of calls in place of Qi's rank. The height is never
smaller than the rank. It counts all calls, the rank only those of successor and limit tapes. -/
namespace QiOutside

open LogicUnity LogicUnity.CrossRepo LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawCallOrder
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)

/-- The height of the tree of calls is at most the rank in the relation of φ. -/
theorem height_le {K : Pat → Prop} (closed : ∀ T i T', K T → rawStep T i = some T' → K T') {code : ℕ → Option Pat} {φ : FormulaR}
    (hφ : HasCallsOn K code φ) {T : Pat} (h : Acc (StepR rawStep) T) :
    K T → ∀ e, code e = some T → ∀ a : Acc (Rel fullModel φ) e, h.rank ≤ a.rank := by
  induction h with
  | intro T hT ih =>
    intro kT e he a
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨T', i, st⟩ => Order.succ_le_of_lt ?_
    obtain ⟨e', h1, h2⟩ := hφ e T he kT i T' st
    exact (ih T' ⟨i, st⟩ (closed T i T' kT st) e' h1 (a.inv h2)).trans_lt (Acc.rank_lt_of_rel a h2)

/-- **One tape, by height.** If the tree of calls from T has a height not less than the ordinal of Z₂ (no such T is known here), then Z₂ with all true
Σ¹₁ sentences does not derive that the calls in a class K with T, closed under calls, are well-founded. -/
theorem one_tape_height {T : Pat} (h : Acc (StepR rawStep) T) (big : Z2BM4.z2Ordinal ≤ h.rank) {K : Pat → Prop} (hT : K T)
    (closed : ∀ T i T', K T → rawStep T i = some T' → K T') {code : ℕ → Option Pat} {e : ℕ} (he : code e = some T) {φ : FormulaR}
    (ar : Arithmetic φ) (hφ : HasCallsOn K code φ) :
    ¬ Nonempty (HilbertDerivation (Plus fun s => Sigma11 s ∧ s.TrueIn fullModel) [] (sentence φ)) := by
  rintro ⟨D⟩
  obtain ⟨o, ho, bd⟩ := bounded_of_true_sigma ar D
  obtain ⟨a, ha⟩ := bd e
  exact absurd ((big.trans (height_le closed hφ h hT e he a)).trans ha) (not_le.2 ho)

end QiOutside

#print axioms QiOutside.one_tape_height
