import LogicUnity.CrossRepo.WideHeaderStackBudget

/-! An archive word can grow after a positive X drain:
one last index k is replaced by any finite list of indices
less than k. This word order is well founded below ω^ω.
It is an auxiliary termination measure, not a raw Qi rank. -/
namespace LogicUnity.CrossRepo.WideNativeWordBudget

open Ordinal

noncomputable def weight : List ℕ→Ordinal.{0}
  | [] => 0
  | k::z => ω^(k:Ordinal.{0})+weight z

theorem weight_append (z w : List ℕ) : weight (z++w)=weight z+weight w := by
  induction z with
  | nil => simp [weight]
  | cons k z ih => simp [weight,ih,add_assoc]

theorem weight_single (k : ℕ) : weight [k]=ω^(k:Ordinal.{0}) := by simp [weight]

theorem weight_lt_power (z : List ℕ) (k : ℕ) (small : ∀ j∈z,j<k) :
    weight z<ω^(k:Ordinal.{0}) := by
  induction z with
  | nil => exact opow_pos _ omega0_pos
  | cons j z ih =>
    apply isPrincipal_add_omega0_opow
    · exact (opow_lt_opow_iff_right one_lt_omega0).mpr (by
        exact_mod_cast small j (List.mem_cons_self ..))
    · exact ih (fun x hx=>small x (List.mem_cons_of_mem _ hx))

theorem bounded_indices (z : List ℕ) : ∃ k,∀ j∈z,j<k := by
  induction z with
  | nil => exact ⟨0,by simp⟩
  | cons j z ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨max (j+1) k,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · exact (Nat.lt_succ_self _).trans_le (le_max_left ..)
    · exact (h x old).trans_le (le_max_right ..)

theorem weight_below (z : List ℕ) : weight z<ω^ω := by
  obtain ⟨k,h⟩ := bounded_indices z
  exact (weight_lt_power z k h).trans ((opow_lt_opow_iff_right one_lt_omega0).mpr
    (natCast_lt_omega0 k))

inductive Replaces : List ℕ→List ℕ→Prop
  | last (z : List ℕ) (k : ℕ) (w : List ℕ) (small : ∀ j∈w,j<k) :
      Replaces (z++w) (z++[k])

theorem descends {w z : List ℕ} (h : Replaces w z) : weight w<weight z := by
  cases h with
  | last z k w small =>
    rw [weight_append,weight_append,weight_single]
    exact add_lt_add_right (weight_lt_power w k small) _

theorem wellFounded : WellFounded Replaces := by
  exact Subrelation.wf (fun h=>descends h) (InvImage.wf weight Ordinal.lt_wf)

theorem induction_on_word {S : Type*} (word : S→List ℕ) (goal : S→Prop)
    (step : ∀ s,(∀ t,Replaces (word t) (word s)→goal t)→goal s) :
    ∀ s,goal s := by
  have wf : WellFounded (InvImage Replaces word) := InvImage.wf word wellFounded
  intro s
  exact wf.induction s (fun t ih=>step t ih)

end LogicUnity.CrossRepo.WideNativeWordBudget

#print axioms LogicUnity.CrossRepo.WideNativeWordBudget.weight_below
#print axioms LogicUnity.CrossRepo.WideNativeWordBudget.wellFounded
