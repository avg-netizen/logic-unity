import LogicUnity.Lanes.AstraA8.HistorySparseFullWorld

/-! Receipt exposure is a property of the saved
tower, not of whether its rank tests admit only
Six or arbitrary clean widths. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Accept : Pat→Prop} {Γ : List ℕ} {W : Pat} {r t : R} {p k x : ℕ}

theorem Real.receipt_bound (u : Real Accept Γ W) (m : x∈Γ) :
    3≤x ∧ x≤W.length := by
  induction Γ with
  | nil => simp at m
  | cons i Γ ih =>
    obtain ⟨old,low,high,_,_⟩ := pushed.mp u
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨low,high⟩
    exact ih old m

theorem Real.exposure (u : Real Accept Γ W) (m : p∈Γ) (b : k∈Γ) (lt : k<p)
    (mt : t∈W.drop (p-1)) (mx : x∈t.1) (lo : x<k) : x≤2 ∨ x∈Γ := by
  induction Γ with
  | nil => simp at m
  | cons i Γ ih =>
    obtain ⟨old,_,_,prior,c⟩ := pushed.mp u
    rcases List.mem_cons.mp m with rfl|m
    · rcases List.mem_cons.mp b with rfl|b
      · omega
      rcases c.1 _ mt _ mx with h|h|h|h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
      · omega
      exact (lo.not_ge (h.1 _ b).le).elim
    have z := (prior.receipt_bound m).2
    rw [List.length_take] at z
    rcases List.mem_cons.mp b with rfl|b
    · omega
    exact (ih old m b).imp_right (List.mem_cons_of_mem _)

/-- Exposed older names are already saved in every
acceptance class, before a particular reminting is
chosen. -/
theorem saved_of_supported_left_for (u : Real Accept Γ W)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (strict : hd r<cutLo r)
    (d : available W r x) (left : x<hd r) :
    x≤2 ∨ x∈Γ := by
  rcases d.2 with sm|⟨z,mz,mx⟩|late
  · exact .inl sm
  · exact u.exposure cut head strict (List.mem_of_mem_take mz) mx left
  omega

#print axioms Real.receipt_bound
#print axioms Real.exposure
#print axioms saved_of_supported_left_for
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
