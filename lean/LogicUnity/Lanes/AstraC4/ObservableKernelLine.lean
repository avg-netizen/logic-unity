import LogicUnity.Lanes.AstraC4.ObservableObstruction

/-! The left-marker comparison excludes a same-sign invariant ternary kernel line. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

/-- A nonzero nonnegative ray preserved by the digit maps cannot be killed by
the ternary-one block if the binary-zero block acts on it nontrivially. -/
theorem no_nonnegative_invariant_ternary_kernel (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r : Rule}
    (hs : I.StrictlyOrients r)
    (rel : RadixRelations (leading I .f) (leading I .t) (leading I .d0) (leading I .d1) (leading I .d2))
    {v : LeadingState 3} (hv : v ≠ 0) (hn : ∀ i, 0 ≤ v i)
    (inv : ∀ s, IsDigit s → ∃ a : ℝ, (leading I s) *ᵥ v = a • v)
    (hf : (leading I .f) *ᵥ v ≠ 0) (hb : (leading I .d1) *ᵥ v = 0) : False := by
  obtain ⟨a,ha⟩ := inv .f trivial
  have ha₀ : a ≠ 0 := by
    intro hz
    exact hf (by simp [ha,hz])
  have weak : observableRow I [.f,.f] v ≤ observableRow I [.d1] v := by
    rw [observableRow_eq_eval I (w := [.f,.f]) (by simp [DigitWord,IsDigit]),
      observableRow_eq_eval I (w := [.d1]) (by simp [DigitWord,IsDigit])]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw .l1 0 j.castSucc) (hn j)
  have hright : observableRow I [.d1] v = 0 := by
    simp [observableRow,observableProduct,observableDigit,hb]
  have hleft : observableRow I [.f,.f] v = (a*a) * leftMarkerRow I v := by
    have act : (leading I .f * leading I .f) *ᵥ v = (a*a) • v := by
      rw [← mulVec_mulVec,ha,Matrix.mulVec_smul,ha,smul_smul]
    simp [observableRow,observableProduct,observableDigit,act,smul_eq_mul]
  have hnonneg : 0 ≤ leftMarkerRow I v := by
    change 0 ≤ ∑ j : Fin 4, leading I .lmark 0 j * v j
    exact Finset.sum_nonneg fun j _ => mul_nonneg (I.nonneg .lmark 0 j.castSucc) (hn j)
  have hz : leftMarkerRow I v = 0 := by
    by_contra hne
    have hp := mul_pos (mul_self_pos.mpr ha₀) (lt_of_le_of_ne hnonneg (Ne.symm hne))
    rw [hleft,hright] at weak
    exact hp.not_ge weak
  have digit_line (s : Sym) : ∃ a : ℝ, (observableDigit I s) *ᵥ v = a • v := by
    by_cases hd : IsDigit s
    · rw [observableDigit_eq I hd]
      exact inv s hd
    · have zero : observableDigit I s = 0 := by cases s <;> simp_all [observableDigit,IsDigit]
      exact ⟨0,by simp [zero]⟩
  have product_line (w : List Sym) : ∃ a : ℝ, (observableProduct I w) *ᵥ v = a • v := by
    induction w with
    | nil => exact ⟨1,by simp⟩
    | cons s w ih =>
      obtain ⟨a,ha⟩ := digit_line s
      obtain ⟨b,hb⟩ := ih
      refine ⟨b*a,?_⟩
      change (observableDigit I s * observableProduct I w) *ᵥ v = _
      rw [← mulVec_mulVec,hb,Matrix.mulVec_smul,ha,smul_smul]
  obtain ⟨hreach,hinvisible⟩ := strict_exact_full_observability I hw h00 hs rel
  let vv : observableReach I (firstCoordinateSeed 3) := ⟨v,by rw [hreach]; trivial⟩
  have hidden : vv ∈ observableInvisible I (firstCoordinateSeed 3) := by
    apply (mem_observableInvisible I _ _).2
    intro w
    obtain ⟨b,hb⟩ := product_line w
    change leftMarkerRow I ((observableProduct I w) *ᵥ v) = 0
    simp [hb,hz]
  rw [hinvisible,Submodule.mem_bot] at hidden
  exact hv (congrArg Subtype.val hidden)

end
end LogicUnity.Lanes.AstraC4
