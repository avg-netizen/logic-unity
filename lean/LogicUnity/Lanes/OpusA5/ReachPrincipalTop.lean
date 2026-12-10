import LogicUnity.Lanes.OpusA5.ReachVeblenUpper

/-!
# LogicUnity.Lanes.OpusA5.ReachPrincipalTop

The principal top (rows `0, 1`): `φ(ω,0) ≤₁ φ(ω,0)·ω`, and `φ(ω,0)·ω = ω^(φ(ω,0)+1)` is
additively principal.  Hence `φ(ω,0)` is the least `a > 0` with `a <₁ b` for some additively
principal `b > a`.

Method: `φ(ω,0) ≤₁ φ(ω,0)·M + γ` for all `M ≥ 1`, `γ ≤ φ(ω,0)` by `reach_multi`, with
`Q = φ(K+1, 0)` (`K ≥ M` and `φ(K+1,0)` above the parameters), which reaches `Q·(K+2)` by
`reach_veblen_zero_mul`; then a limit step (`reach_of_cofinal`).
-/

namespace LogicUnity.Lanes.OpusA5

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

/-- A finite tuple below a limit `b` is bounded below `b`. -/
theorem exists_bound_fin {b : Ord} (hb : IsSuccLimit b) {k : ℕ} (t : Fin k → Ord)
    (ht : ∀ i, t i < b) : ∃ c < b, ∀ i, t i < c := by
  refine ⟨Finset.univ.sup t + 1, hb.add_one_lt ?_, fun i =>
    Order.lt_add_one_iff.2 (Finset.le_sup (Finset.mem_univ i))⟩
  exact (Finset.sup_lt_iff hb.bot_lt).2 fun i _ => ht i

/-- If `a` reaches every point below the limit `b` (cofinally), it reaches `b`. -/
theorem reach_of_cofinal (hR : presents allowed true R) (h1 : allowed 1) {a b : Ord}
    (hab : a ≤ b) (hb : IsSuccLimit b) (h : ∀ c < b, ∃ c', c ≤ c' ∧ c' < b ∧ R 1 a c') :
    R 1 a b := by
  rw [hR.2 1 one_pos h1]
  refine ⟨hab, fun blocks hlen n p hs v hv => ?_⟩
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [k], _ =>
    rw [sigma_single, sigma_single]
    constructor
    · rintro ⟨t, ht, hn⟩; exact ⟨t, fun i => (ht i).trans_le hab, hn⟩
    · rintro ⟨t, ht, hn⟩
      obtain ⟨c, hcb, htc⟩ := exists_bound_fin hb t ht
      obtain ⟨c', hcc', hc'b, hr⟩ := h c hcb
      have hr' := hr
      rw [hR.2 1 one_pos h1] at hr'
      have key := hr'.2 [k] (by simp) n p hs v hv
      rw [sigma_single, sigma_single] at key
      exact key.2 ⟨t, fun i => (htc i).trans_le hcc', hn⟩
  | _ :: _ :: _, h => simp at h

theorem veblen_omega_principal : IsPrincipal (· + ·) (veblen ω 0) := by
  have : ω ^ veblen ω 0 = veblen ω 0 := by
    rw [← veblen_zero_apply]; exact veblen_veblen_of_lt omega0_pos 0
  rw [← this]; exact isPrincipal_add_omega0_opow _

/-- Cofinally below `φ(ω,0)`, principal points `Q` reach `Q·M + d`. -/
theorem exists_Q_top (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {M : ℕ} (hM : 1 ≤ M) {η d : Ord}
    (hη : η < veblen ω 0) (hd : d < veblen ω 0) :
    ∃ Q, η < Q ∧ Q < veblen ω 0 ∧ IsPrincipal (· + ·) Q ∧ R 1 Q (Q * M + d) := by
  obtain ⟨o, ho, hηo⟩ := (isNormal_veblen_zero.lt_iff_exists_lt isSuccLimit_omega0).1
    (max_lt hη hd)
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ho
  set K := max n M
  set Q := veblen ((K + 1 : ℕ) : Ord) 0
  have hnQ : veblen (n : Ord) 0 ≤ Q :=
    veblen_zero_le_veblen_zero.2 (by exact_mod_cast (le_max_left n M).trans (Nat.le_succ _))
  have hηQ : max η d < Q := hηo.trans_le hnQ
  refine ⟨Q, (le_max_left _ _).trans_lt hηQ, veblen_zero_lt_veblen_zero.2 (nat_lt_omega0 _),
    principal_veblen (K + 1) 0, ?_⟩
  have hr := reach_veblen_zero_mul hR h1 hal K
  refine row1_mono hR h1 hr (le_self_add.trans' ?_) ?_
  · simpa using mul_le_mul_left' (show (1 : Ord) ≤ M by exact_mod_cast hM) Q
  · calc Q * M + d ≤ Q * M + Q := (add_le_add_iff_left _).2 ((le_max_right _ _).trans hηQ.le)
      _ = Q * ((M + 1 : ℕ) : Ord) := by rw [Nat.cast_succ, mul_add_one]
      _ ≤ Q * ((K + 2 : ℕ) : Ord) := mul_le_mul_left'
          (by exact_mod_cast (show M + 1 ≤ K + 2 by omega)) Q

/-- One level: from `φ(ω,0) ≤₁ φ(ω,0)·M` to `φ(ω,0) ≤₁ φ(ω,0)·M + γ`, `γ ≤ φ(ω,0)`. -/
theorem reach_veblen_omega_step (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {M : ℕ} (hM : 1 ≤ M)
    (hbase : R 1 (veblen ω 0) (veblen ω 0 * M)) :
    ∀ γ ≤ veblen ω 0, R 1 (veblen ω 0) (veblen ω 0 * M + γ) := by
  intro γ
  induction γ using Ordinal.induction with
  | h γ IH =>
  intro hγa
  rcases eq_or_ne γ 0 with rfl | hγ0
  · simpa using hbase
  · exact reach_multi hR h1 hal hM veblen_omega_principal le_rfl (pos_iff_ne_zero.2 hγ0) hγa
      (fun d hd => IH d hd (hd.le.trans hγa))
      (fun η hη d hd => exists_Q_top hR h1 hal hM hη (hd.trans_le hγa))

/-- `φ(ω,0) ≤₁ φ(ω,0)·M` for every `M ≥ 1`. -/
theorem reach_veblen_omega_nat (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) :
    ∀ M : ℕ, 1 ≤ M → R 1 (veblen ω 0) (veblen ω 0 * M) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simpa using row_refl hR one_pos h1 (veblen ω 0)
  | succ M hM IHM =>
    have := reach_veblen_omega_step hR h1 hal hM IHM (veblen ω 0) le_rfl
    rwa [Nat.cast_succ, mul_add_one]

theorem veblen_omega_mul_omega :
    (veblen ω 0 : Ord) * ω = ω ^ (veblen ω 0 + 1) := by
  have : ω ^ veblen ω 0 = veblen ω 0 := by
    rw [← veblen_zero_apply]; exact veblen_veblen_of_lt omega0_pos 0
  rw [opow_add, opow_one, this]

/-- `φ(ω,0)·ω` is additively principal and above `φ(ω,0)`. -/
theorem principal_top :
    (veblen ω 0 : Ord) < veblen ω 0 * ω ∧ IsPrincipal (· + ·) ((veblen ω 0 : Ord) * ω) := by
  refine ⟨?_, by rw [veblen_omega_mul_omega]; exact isPrincipal_add_omega0_opow _⟩
  simpa using (mul_lt_mul_iff_right₀ (veblen_pos (o := ω) (a := 0))).2 one_lt_omega0

/-- **The principal top**: `φ(ω,0) ≤₁ φ(ω,0)·ω` (rows `0, 1`). -/
theorem reach_veblen_omega_top (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) : R 1 (veblen ω 0) (veblen ω 0 * ω) := by
  have ha0 : (0 : Ord) < veblen ω 0 := veblen_pos
  have hlim : IsSuccLimit (veblen ω 0 * ω) :=
    isSuccLimit_iff_omega0_dvd.2 ⟨mul_ne_zero ha0.ne' omega0_ne_zero, by
      rw [veblen_omega_mul_omega]
      simpa using opow_dvd_opow ω (le_add_self : (1 : Ord) ≤ veblen ω 0 + 1)⟩
  refine reach_of_cofinal hR h1 principal_top.1.le
    hlim fun c hc => ?_
  obtain ⟨o, ho, hco⟩ := ((isNormal_mul_right ha0).lt_iff_exists_lt isSuccLimit_omega0).1 hc
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ho
  refine ⟨veblen ω 0 * ((n + 1 : ℕ) : Ord), hco.le.trans (mul_le_mul_left'
    (by exact_mod_cast Nat.le_succ n) _), (mul_lt_mul_iff_right₀ ha0).2 (nat_lt_omega0 _),
    reach_veblen_omega_nat hR h1 hal (n + 1) (Nat.succ_pos n)⟩

/-- **`φ(ω,0)` is the least `a > 0` that `≤₁`-reaches an additively principal `b > a`**
(rows `0, 1`). -/
theorem isLeast_reach_principal (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) :
    IsLeast {a : Ord | 0 < a ∧ ∃ b, a < b ∧ IsPrincipal (· + ·) b ∧ R 1 a b} (veblen ω 0) :=
  ⟨⟨veblen_pos, _, principal_top.1, principal_top.2, reach_veblen_omega_top hR h1 hal⟩,
    fun _ ⟨ha, _, hab, hb, hr⟩ => veblen_omega_le_of_reach_principal hR h1 ha hab hb hr⟩

theorem canon_isLeast_reach_principal :
    IsLeast {a : Ord | 0 < a ∧ ∃ b, a < b ∧ IsPrincipal (· + ·) b ∧
      Proofs.N27.canon (· ≤ 1) true 1 a b} (veblen ω 0) :=
  isLeast_reach_principal (Proofs.N27.presents_canon _ _) (by decide) (fun _ h => h)

end LogicUnity.Lanes.OpusA5

#print axioms LogicUnity.Lanes.OpusA5.reach_of_cofinal
#print axioms LogicUnity.Lanes.OpusA5.reach_veblen_omega_nat
#print axioms LogicUnity.Lanes.OpusA5.reach_veblen_omega_top
#print axioms LogicUnity.Lanes.OpusA5.isLeast_reach_principal
#print axioms LogicUnity.Lanes.OpusA5.canon_isLeast_reach_principal
