import LogicUnity.CrossRepo.Wilken2021TSAssign

noncomputable section
open Ordinal Classical
namespace LogicUnity.CrossRepo.Wilken2021
local notation "O" => TSOrd
local notation "S" => List TSOrd

private theorem base_le {t : O} (h : IsE1 t) : 1 ≤ t :=
  h.elim (fun e => e.ge) (fun e => (one_lt_of_eps e).le)

private theorem path_ref {t a : O} {s : S} (h : MultPath t s a) (e : IsEps a)
    (u : a < infOp t) : RefEnd t s a := by
  induction h with
  | first l _ _ => exact .first l e u
  | step _ f l c _ _ ih => exact .step (ih f (l.trans u)) l e u c

theorem MultPath.tracking {t a : O} {s : S} (h : MultPath t s a) (ht : IsE1 t)
    (p : IsAddPrincipal a) (u : a < infOp t) : IsTS t s := by
  rw [IsTS, max_eq_left (base_le ht)]
  cases h with
  | first l _ _ => exact .single p l.le u
  | step r e l c _ _ => exact .more (path_ref r e (l.trans u)) p ((one_lt_of_eps e).trans l) u c

theorem MultPath.prefix_spec {t a : O} {s r : S} {x : O} (h : MultPath t s a)
    (q : r ++ [x] <+: s) : tsBase t x = r ++ [x] ∧ (r ++ [x]).Sublist (locList t x) := by
  induction h with
  | first _ e l =>
    rcases List.prefix_concat_iff (l₂ := []) |>.mp q with h | h
    · have hx := congrArg List.getLast? h
      simp at hx
      subst x
      rw [h]
      exact ⟨e, l⟩
    · simp at h
  | step _ _ _ _ e l ih =>
    rcases List.prefix_concat_iff.mp q with h | h
    · have hx := congrArg List.getLast? h
      simp at hx
      subst x
      rw [h]
      exact ⟨e, l⟩
    · exact ih h

theorem tsBase_self {t : O} (h : IsE1 t) : tsBase t t = [t] := by
  apply tsBase_small h _ (fun k => lt_irrefl _ k.2)
  simpa only [opow_one] using opow_le_opow_right (zero_lt_one.trans_le (base_le h))
    (one_lt_omega0.le : (1 : O) ≤ ω)

theorem lemma_3_21_1 {t a : O} (ht : IsE1 t) (p : IsAddPrincipal a) (m : IsMultPrincipal a)
    (h : t ≤ a) (u : a < infOp t) : (tsBase t a).getLast? = some a ∧
    ∀ r x, r ++ [x] <+: tsBase t a → tsBase t x = r ++ [x] := by
  rcases h.eq_or_lt with rfl | h
  · rw [tsBase_self ht]
    refine ⟨rfl, fun r x q => ?_⟩
    rcases List.prefix_concat_iff (l₂ := []) |>.mp q with e | e
    · have hx := congrArg List.getLast? e
      simp at hx
      subst x
      rw [e, tsBase_self ht, List.nil_append]
    · simp at e
  have H := lemma_3_21_mult ht p m h u
  refine ⟨?_, fun _ _ q => (H.prefix_spec q).1⟩
  generalize tsBase t a = s at H ⊢
  cases H <;> simp

theorem tsBase_mem_TS_of_mult_or_small {t a : O} (ht : IsE1 t) (p : IsAddPrincipal a)
    (h : t ≤ a) (u : a < infOp t) (k : IsMultPrincipal a ∨ a ≤ t ^ ω) : IsTS t (tsBase t a) := by
  by_cases m : IsMultPrincipal a ∧ t < a
  · exact (lemma_3_21_mult ht p m.1 m.2 u).tracking ht p u
  have e : tsBase t a = [a] := by
    rcases k with k | k
    · have eq := h.eq_of_not_lt (fun l => m ⟨k, l⟩)
      subst a
      exact tsBase_self ht
    · exact tsBase_small ht k m
  rw [e, IsTS, max_eq_left (base_le ht)]
  exact .single p h u

/-- Exact cancellation in the principal quotient used in both 3.20 and 3.24. -/
theorem principal_quotient {a b : O} (pa : IsAddPrincipal a) (pb : IsAddPrincipal b)
    (l : a < b) : a * (b / a) = b ∧ IsAddPrincipal (b / a) ∧ 1 < b / a ∧ b / a ≤ b := by
  obtain ⟨x, rfl⟩ := principal_eq_opow pa.1 pa.2
  obtain ⟨y, rfl⟩ := principal_eq_opow pb.1 pb.2
  have xy := (opow_lt_opow_iff_right one_lt_omega0).mp l
  have e : (ω : O) ^ x * ω ^ (y - x) = ω ^ y := by
    rw [← opow_add, Ordinal.add_sub_cancel_of_le xy.le]
  have d := congrArg (fun z => z / (ω : O) ^ x) e
  rw [Ordinal.mul_div_cancel _ pa.2] at d
  rw [← d]
  refine ⟨e, ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩,
    one_lt_opow.mpr ⟨one_lt_omega0, ?_⟩, ?_⟩
  · intro z
    rw [z, opow_zero, mul_one] at e
    exact l.ne e
  · calc
      _ = 1 * (ω : O) ^ (y - x) := (one_mul _).symm
      _ ≤ _ := (mul_le_mul_left (Order.one_le_iff_ne_zero.mpr pa.2) _).trans e.le

#print axioms MultPath.tracking
#print axioms MultPath.prefix_spec
#print axioms tsBase_self
#print axioms lemma_3_21_1
#print axioms tsBase_mem_TS_of_mult_or_small
#print axioms principal_quotient
end LogicUnity.CrossRepo.Wilken2021
