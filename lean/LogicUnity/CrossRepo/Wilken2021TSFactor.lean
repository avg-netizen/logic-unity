import LogicUnity.CrossRepo.Wilken2021TSSound

noncomputable section
open Ordinal Classical
namespace LogicUnity.CrossRepo.Wilken2021
local notation "O" => TSOrd
local notation "S" => List TSOrd

/-- A bound for every coordinate, with the terminal coordinate designated. -/
def BoundedEnd (a : O) (s : S) (x : O) :=
  ∃ r, s = r ++ [x] ∧ (∀ y ∈ r, y < a) ∧ x ≤ a

private theorem mult_end (t a : O) : BoundedEnd a (tsMult t a) a := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    rw [tsMult]
    split
    · rename_i k
      obtain ⟨r, e, h, _⟩ := ih _ k.2
      refine ⟨_, rfl, ?_, le_rfl⟩
      rw [e]
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (h y hy).trans k.2
      · rw [List.mem_singleton.mp hy]; exact k.2
    · exact ⟨[], rfl, by simp, le_rfl⟩

private theorem prod_principal {a b : O} (p : IsAddPrincipal a) (q : IsAddPrincipal b) :
    IsAddPrincipal (a * b) := by
  obtain ⟨x, rfl⟩ := principal_eq_opow p.1 p.2
  obtain ⟨y, rfl⟩ := principal_eq_opow q.1 q.2
  rw [← opow_add]
  exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩

def FactorEnd (a b : O) (s : S) := ∃ x, BoundedEnd a s x ∧ IsAddPrincipal x ∧
  b ≤ x ∧ ∃ z, (z = 1 ∨ b ≤ z) ∧ x = z * b

private theorem candidate_end {a p b x : O} (q : IsAddPrincipal b) (u : b ≤ a)
    (e : p * b = a) (h : x ≤ p) (k : b ≤ x → IsAddPrincipal x) :
    FactorEnd a b (tsCandidate x b) := by
  rw [tsCandidate]
  split
  · obtain ⟨r, f, d, _⟩ := mult_end x b
    exact ⟨b, ⟨r, f, fun y hy => (d y hy).trans_le u, u⟩, q, le_rfl, 1, .inl rfl, (one_mul _).symm⟩
  · rename_i n
    have l := le_of_not_gt n
    have g : 1 ≤ x := (Order.one_le_iff_ne_zero.mpr q.2).trans l
    exact ⟨x * b, ⟨[], rfl, by simp, (mul_le_mul_left h b).trans e.le⟩,
      prod_principal (k l) q, (one_mul b).symm.le.trans (mul_le_mul_left g b), x, .inr l, rfl⟩

private theorem prepend {a b : O} {s r : S} (h : FactorEnd a b s) (d : ∀ x ∈ r, x < a) :
    FactorEnd a b (r ++ s) := by
  obtain ⟨x, ⟨v, rfl, w, u⟩, k⟩ := h
  refine ⟨x, ⟨r ++ v, (List.append_assoc _ _ _).symm, ?_, u⟩, k⟩
  intro z hz
  exact (List.mem_append.mp hz).elim (d z) (w z)

private theorem insert_end {a p t b : O} (q : IsAddPrincipal b) (u : b ≤ a)
    (e : p * b = a) (l : p < a) {s : S} (h : ∀ x ∈ s, x ≤ p ∧ IsAddPrincipal x)
    (n : s ≠ []) : FactorEnd a b (tsInsertRev t b s) := by
  induction s with
  | nil => contradiction
  | cons x r ih =>
    have k := h x (by simp)
    have C := candidate_end q u e k.1 (fun _ => k.2)
    cases r with
    | nil => exact C
    | cons y r =>
      rw [tsInsertRev]
      split
      · apply prepend C
        intro z hz
        exact (h z (List.mem_cons_of_mem _ (List.mem_reverse.mp hz))).1.trans_lt l
      · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (by simp)

private theorem join_end {a p t b : O} (q : IsAddPrincipal b) (u : b ≤ a)
    (e : p * b = a) (l : p < a) {s : S} (h : ∀ x ∈ s, x ≤ p ∧ IsAddPrincipal x)
    (n : s ≠ []) : FactorEnd a b (tsJoin t b s) := by
  unfold tsJoin
  have K := insert_end (t := t) (s := s.reverse) q u e l
    (fun x hx => h x (List.mem_reverse.mp hx)) (by simpa)
  cases F : s.reverse with
  | nil => simp [n] at F
  | cons x r =>
    simp only [F] at K
    dsimp only
    split
    · exact ⟨b, ⟨s, rfl, fun y hy => (h y hy).1.trans_lt l, u⟩, q, le_rfl, 1, .inl rfl, (one_mul _).symm⟩
    · exact K

theorem tsBase_bar_factor {t a : O} (ht : IsE1 t) (p : IsAddPrincipal a)
    (d : t < a) (u : a < infOp t) :
    let x := bar (baseΩ t) a
    t ≤ x ∧ x < a ∧ IsAddPrincipal x ∧ x * (a / x) = a ∧
      IsAddPrincipal (a / x) ∧ 1 < a / x ∧ a / x ≤ a := by
  have L := baseLadder ht
  have D : baseΩ t 0 < a := by rw [baseΩ_zero]; exact d
  have A := isTheta0_of_lt_oneInf L p.1 D.le u
  have B := bar_lt L A D
  have H := Omega_le_bar L A
  have P : IsAddPrincipal (bar (baseΩ t) a) :=
    ⟨(bar_isTheta0 L A).2.1, (L.zero_pos.trans_le H).ne'⟩
  exact ⟨H, B, P, principal_quotient P p B⟩

/-- The factor bound in the recursive branch needs only the coordinate bounds
and principality for the smaller input. No hypothesis about the insertion index. -/
theorem lemma_3_21_2_step {t a : O} (ht : IsE1 t) (p : IsAddPrincipal a)
    (d : t < a) (u : a < infOp t) (m : ¬ IsMultPrincipal a) (w : t ^ ω < a)
    (ih : let x := bar (baseΩ t) a
          tsBase t x ≠ [] ∧ ∀ y ∈ tsBase t x, y ≤ x ∧ IsAddPrincipal y) :
    FactorEnd a (a / bar (baseΩ t) a) (tsBase t a) := by
  obtain ⟨_, l, _, e, q, _, v⟩ := tsBase_bar_factor ht p d u
  have g : 1 ≤ t := ht.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)
  have J := join_end (t := t) q v e l ih.2 ih.1
  rw [tsBase, max_eq_left g, tsAt, if_neg u.ne, if_neg (fun h => m h.1), if_neg w.not_ge,
    dif_pos l]
  simpa only [tsBase, max_eq_left g] using J

#print axioms tsBase_bar_factor
#print axioms lemma_3_21_2_step
end LogicUnity.CrossRepo.Wilken2021
