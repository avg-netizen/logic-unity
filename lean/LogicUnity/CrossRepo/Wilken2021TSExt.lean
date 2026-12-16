import LogicUnity.CrossRepo.Wilken2021TSSound

noncomputable section
open Ordinal Classical
namespace LogicUnity.CrossRepo.Wilken2021
local notation "O" => TSOrd
local notation "S" => List TSOrd

theorem segmentMu_endpoint (i : O) : segmentMu (upsilon (i + 1)) = upsilon (i + 1 + 1) := by
  have h : ∃ j, upsilon (i + 1) = upsilon (j + 1) := ⟨i, rfl⟩
  rw [segmentMu, dif_pos h, muExt, if_pos (show upsilon (i + 1) = oneInf (baseΩ (max (upsilon h.choose) 1)) by
    exact h.choose_spec.trans (upsilon_add_one _)), upsilon_add_one (i + 1),
    max_eq_left (one_lt_of_eps (upsilon_succ_eps i)).le]

private theorem interior {l x : O} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l)
    (h : max (upsilon (l + m)) 1 < x) (u : x < infOp (max (upsilon (l + m)) 1)) :
    segmentMu x = muBase (max (upsilon (l + m)) 1) x := by
  rw [← upsilon_add_one] at u
  have d := (le_max_left _ _).trans_lt h
  have n : ¬ ∃ i, x = upsilon (i + 1) := by
    rintro ⟨i, rfl⟩
    have b := upsilon_strictMono.lt_iff_lt.mp u
    have k : i < l + m := lt_of_not_ge (fun e => b.not_ge (add_le_add_left e 1))
    exact (upsilon_strictMono.lt_iff_lt.mp d).not_ge (Order.succ_le_of_lt k)
  rw [segmentMu, dif_neg n, upsilonSeg_unique L d.le u]

private theorem prefix_RS {l : O} (L : l = 0 ∨ Order.IsSuccLimit l) (m : ℕ) :
    IsLamRS l (segPrefix l m) := ⟨L, m, [], by simp, .inl rfl⟩

private theorem endpoint_append {l b : O} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ)
    (p : IsAddPrincipal b) (d : 1 < b) (u : b ≤ upsilon (l + (↑(n+1 : ℕ) : O) + 1)) :
    IsLamTS l (segPrefix l (n+1) ++ [b]) := by
  have r := prefix_RS L (n+1)
  rw [segPrefix] at r ⊢
  refine ⟨L, b, p, .inr ⟨_, _, List.append_assoc _ _ _, r, d, ?_⟩⟩
  rw [segmentMu_endpoint]
  simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using u

private theorem prefix_TS {l : O} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ) :
    IsLamTS l (segPrefix l (n+1)) := by
  have e := upsilon_succ_eps (l + n)
  have d := one_lt_of_eps e
  have p : IsAddPrincipal (upsilon (l + n + 1)) := ⟨principal_of_eps e, (zero_lt_one.trans d).ne'⟩
  rw [segPrefix]
  cases n with
  | zero =>
    refine ⟨L, _, p, .inl ⟨rfl, ?_, ?_⟩⟩
    · simpa using (upsilon_lt_add_one (upsilon_zero_or_eps l)).le
    · simp
  | succ n => exact endpoint_append L n p d le_rfl

private theorem ref_data {t x : O} {s : S} (h : RefEnd t s x) :
    t < x ∧ x < infOp t ∧ ∃ r, s = r ++ [x] := by
  induction h with
  | first d _ u => exact ⟨d, u, [], rfl⟩
  | step _ d _ u _ ih => exact ⟨ih.1.trans d, u, _, rfl⟩

theorem lift_tracking {l : O} {m : ℕ} {s : S} (L : l = 0 ∨ Order.IsSuccLimit l)
    (h : IsTS (upsilon (l + m)) s) : IsLamTS l (segPrefix l m ++ s) := by
  unfold IsTS at h
  cases h with
  | single p d u =>
    rw [← upsilon_add_one] at u
    cases m with
    | zero =>
      simp only [Nat.cast_zero, add_zero] at d u
      exact ⟨L, _, p, .inl ⟨rfl, (le_max_left _ _).trans d, u.le⟩⟩
    | succ n =>
      apply endpoint_append L n p _ u.le
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at d
      exact (one_lt_of_eps (upsilon_succ_eps _)).trans_le ((le_max_left _ _).trans d)
  | @more s x b r p d _ c =>
    obtain ⟨a, u, v, rfl⟩ := ref_data r
    refine ⟨L, b, p, .inr ⟨segPrefix l m ++ v, x, by simp, ?_, d, ?_⟩⟩
    · exact ⟨L, m, v ++ [x], List.append_assoc _ _ _, .inr ⟨x, r⟩⟩
    · rwa [interior L a u]

/-- Pointwise reduction: the only required base result is for this very argument,
and only outside the two explicit successor-segment branches. -/
theorem tsExt_mem_of_base {a : O} (p : IsAddPrincipal a)
    (H : ∀ t, IsE1 t → t ≤ a → a < infOp t → IsTS t (tsBase t a)) : IsExtTS (tsExt a) := by
  obtain ⟨L, d, u⟩ := upsilonSeg_spec a
  unfold tsExt
  generalize upsilonSeg a = z at L d u ⊢
  obtain ⟨l, m⟩ := z
  change upsilon (l + m) ≤ a at d
  change a < upsilon (l + m + 1) at u
  have T : IsTS (upsilon (l + m)) (tsBase (upsilon (l + m)) a) := by
    let t := upsilon (l + m)
    have K := H (max t 1) (isE1_max (upsilon_zero_or_eps _))
      (max_le d (Order.one_le_iff_ne_zero.mpr p.2)) (by rw [← upsilon_add_one]; exact u)
    simpa only [IsTS, tsBase, max_assoc, max_self] using K
  refine ⟨l, ?_⟩
  cases m with
  | zero =>
    simpa only [Nat.cast_zero, add_zero, segPrefix, List.nil_append, ↓reduceIte] using lift_tracking L T
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split
    · exact prefix_TS L n
    · rename_i ne
      split
      · have e : ω ^ upsilon (l + (↑(n+1 : ℕ) : O)) = upsilon (l + (↑(n+1 : ℕ) : O)) := by
          simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, upsilon_succ_eps]
        obtain ⟨_, q, gt, le⟩ := principal_quotient
          ⟨principal_of_eps e, (zero_lt_one.trans (one_lt_of_eps e)).ne'⟩ p (d.lt_of_ne (Ne.symm ne))
        exact endpoint_append L n q gt (le.trans u.le)
      · exact lift_tracking L T

theorem tsExt_mem_of_mult {a : O} (p : IsAddPrincipal a) (m : IsMultPrincipal a) :
    IsExtTS (tsExt a) := tsExt_mem_of_base p fun _ ht l u =>
  tsBase_mem_TS_of_mult_or_small ht p l u (.inl m)

#print axioms tsExt_mem_of_mult
#print axioms segmentMu_endpoint
#print axioms lift_tracking
#print axioms tsExt_mem_of_base
end LogicUnity.CrossRepo.Wilken2021
