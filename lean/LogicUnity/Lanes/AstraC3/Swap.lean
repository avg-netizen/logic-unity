import LogicUnity.TrackC.ProofsBitMoments
import LogicUnity.Lanes.AstraC3.Nilpotence

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC Matrix
noncomputable section

/-- Substituting F+E for F and −E for E preserves vanishing of every word
with at least a specified number of occurrences of E. -/
theorem change_binary_base {n : ℕ} (F E P : Matrix (Fin n) (Fin n) ℝ) (m : List Bool)
    (kill : ∀ t : List Bool, m.count true ≤ t.count true → t.length = m.length →
      P * bitTerm F E t = 0) : P * bitTerm (F+E) (-E) m = 0 := by
  induction m generalizing P with
  | nil => simpa [bitTerm] using kill [] le_rfl rfl
  | cons b m ih =>
    have step (c : Bool) (hbc : b = true → c = true) :
        (P * (if c then E else F)) * bitTerm (F+E) (-E) m = 0 := by
      apply ih
      intro t hit hlen
      have hc : (b::m).count true ≤ (c::t).count true := by
        cases b <;> cases c <;> simp_all <;> omega
      simpa only [bitTerm,List.map_cons,List.prod_cons, Matrix.mul_assoc] using
        kill (c::t) hc (by simp [hlen])
    cases b with
    | false =>
      have hf := step false (by simp)
      have he := step true (by simp)
      simp only [Bool.false_eq_true, if_false, if_true] at hf he
      simp only [bitTerm,List.map_cons,List.prod_cons,Bool.false_eq_true,if_false,← Matrix.mul_assoc,
        Matrix.mul_add,Matrix.add_mul] at *
      rw [hf,he,add_zero]
    | true =>
      have he := step true (by simp)
      simp only [bitTerm,List.map_cons,List.prod_cons,if_true,← Matrix.mul_assoc,
        Matrix.mul_neg,Matrix.neg_mul] at *
      rw [he,neg_zero]

private def mask4 (a b c d : ℕ) : List Bool :=
  List.replicate a false ++ true :: (List.replicate b false ++ true ::
    (List.replicate c false ++ true :: (List.replicate d false ++ [true])))

private theorem mask4_eval {n : ℕ} (F E : Matrix (Fin n) (Fin n) ℝ) (a b c d : ℕ) :
    bitTerm F E (mask4 a b c d) = F^a * E * (F^b * E) * (F^c * E) * (F^d * E) := by
  simp [bitTerm,mask4,Matrix.mul_assoc]

private theorem first_hit (m : List Bool) (h : 0 < m.count true) :
    ∃ a t, m = List.replicate a false ++ true :: t := by
  induction m with
  | nil => simp at h
  | cons b m ih =>
    cases b
    · obtain ⟨a,t,rfl⟩ := ih (by simpa using h)
      exact ⟨a+1,t,by simp [List.replicate_succ]⟩
    · exact ⟨0,m,by simp⟩

private theorem count_rep (n : ℕ) : (List.replicate n false).count true = 0 := by
  induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ] using ih

private theorem word_zero (F E : Block)
    (four : ∀ a b c d : ℕ, F^a * E * (F^b*E) * (F^c*E) * (F^d*E) = 0)
    (m : List Bool) (hm : 4 ≤ m.count true) : bitTerm F E m = 0 := by
  obtain ⟨a,m,rfl⟩ := first_hit m (by omega)
  simp only [List.count_append,count_rep,zero_add,List.count_cons_self] at hm
  obtain ⟨b,m,rfl⟩ := first_hit m (by omega)
  simp only [List.count_append,count_rep,zero_add,List.count_cons_self] at hm
  obtain ⟨c,m,rfl⟩ := first_hit m (by omega)
  simp only [List.count_append,count_rep,zero_add,List.count_cons_self] at hm
  obtain ⟨d,m,rfl⟩ := first_hit m (by omega)
  simpa [bitTerm,Matrix.mul_assoc] using congrArg (· * bitTerm F E m) (four a b c d)

theorem swap_four (F T : Block)
    (rev : let E := F-T
           ∀ a b c d : ℕ, T^a * E * (T^b*E) * (T^c*E) * (T^d*E) = 0) :
    let E := T-F
    ∀ a b c d : ℕ, F^a * E * (F^b*E) * (F^c*E) * (F^d*E) = 0 := by
  dsimp only
  intro a b c d
  rw [← mask4_eval]
  have h := change_binary_base T (F-T) 1 (mask4 a b c d) (by
    intro t ht _
    rw [Matrix.one_mul]
    apply word_zero T (F-T) rev
    simpa [mask4,count_rep] using ht)
  simpa [show T+(F-T)=F by abel,neg_sub] using h

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.change_binary_base
#print axioms LogicUnity.Lanes.AstraC3.swap_four
