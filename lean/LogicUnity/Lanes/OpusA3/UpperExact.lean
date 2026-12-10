import LogicUnity.Lanes.OpusA3.UpperBlock

/-!
# LogicUnity.Lanes.OpusA3.UpperExact

The exact reach of `ω^β` below `φ(ω,0)`: for `β ≠ 0`, `ω^β < φ(ω,0)`, `0 < γ ≤ ω^β`,
`ω^β ≤₁ ω^β + γ ↔ ω^γ ∣ β` (rows `0, 1`).  The direction `→` holds for every `allowed`
(from lane OpusA's invariant `reach_closure`); `←` is `reach_block`.
-/

namespace LogicUnity.Lanes.OpusA3

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA

variable {allowed : ℕ → Prop} {R : Rows}

/-- Closure of `β` under `η ↦ η + ω^ζ` for all `ζ < γ` gives `ω^γ ∣ β`. -/
theorem dvd_of_closed {β γ : Ord} (hγ : γ ≠ 0)
    (hcl : ∀ ζ < γ, ∀ η < β, η + ω ^ ζ < β) : ω ^ γ ∣ β := by
  have hd0 : ω ^ γ ≠ 0 := (opow_pos _ omega0_pos).ne'
  rw [dvd_iff_mod_eq_zero]
  by_contra hr
  set r := β % ω ^ γ
  set η := ω ^ γ * (β / ω ^ γ)
  have hβ : η + r = β := div_add_mod β (ω ^ γ)
  obtain ⟨ζ, hζ, n, hn⟩ := (lt_omega0_opow hγ).1 (mod_lt β hd0)
  have hit : ∀ m : ℕ, η + ω ^ ζ * (m : Ord) < β := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [← hβ]; exact lt_add_of_pos_right η (pos_iff_ne_zero.2 hr)
    | succ m ih =>
      rw [Nat.cast_succ, mul_add_one, ← add_assoc]
      exact hcl ζ hζ _ ih
  have := hit n
  rw [← hβ] at this
  exact absurd ((add_lt_add_iff_left η).1 this) (not_lt.2 hn.le)

/-- **Lower half of the exact reach** (any `allowed`): `ω^β ≤₁ ω^β + γ` with
`0 < γ ≤ ω^β` forces `ω^γ ∣ β`. -/
theorem dvd_of_reach (hR : presents allowed true R) (h1 : allowed 1) {β γ : Ord}
    (hγ : γ ≠ 0) (hγa : γ ≤ ω ^ β) (h : R 1 (ω ^ β) (ω ^ β + γ)) : ω ^ γ ∣ β := by
  have hcl := reach_closure hR h1 γ (ω ^ β) h hγa
  refine dvd_of_closed hγ fun ζ hζ η hη => ?_
  have h2 := hcl ζ hζ (ω ^ η) ((opow_lt_opow_iff_right one_lt_omega0).2 hη)
  rw [B, ← opow_add] at h2
  exact (opow_lt_opow_iff_right one_lt_omega0).1 h2

/-- **The exact reach of `ω^β` below `φ(ω,0)`** (rows `0, 1`). -/
theorem reach_iff_dvd (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {β γ : Ord} (hβ0 : β ≠ 0) (ha : ω ^ β < veblen ω 0)
    (hγ : γ ≠ 0) (hγa : γ ≤ ω ^ β) :
    R 1 (ω ^ β) (ω ^ β + γ) ↔ ω ^ γ ∣ β :=
  ⟨dvd_of_reach hR h1 hγ hγa, fun hd => reach_block hR h1 hal γ β hd hβ0 ha⟩

/-- Canonical-relation instance. -/
theorem canon_reach_iff_dvd {β γ : Ord} (hβ0 : β ≠ 0) (ha : ω ^ β < veblen ω 0)
    (hγ : γ ≠ 0) (hγa : γ ≤ ω ^ β) :
    Proofs.N27.canon (· ≤ 1) true 1 (ω ^ β) (ω ^ β + γ) ↔ ω ^ γ ∣ β :=
  reach_iff_dvd (Proofs.N27.presents_canon _ _) (by decide) (fun _ h => h) hβ0 ha hγ hγa


/-- **The `≤₁`-successors of `ε₀`** are exactly `[ε₀, ε₀·2]` (rows `0, 1`). -/
theorem reach_epsilon_zero_iff (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) (c : Ord) :
    R 1 (veblen 1 0) c ↔ veblen 1 0 ≤ c ∧ c ≤ veblen 1 0 + veblen 1 0 := by
  have hD := reach_epsilon_zero_double hR h1 hal
  constructor
  · intro h
    refine ⟨row_le hR one_pos h1 h, not_lt.1 fun hc => ?_⟩
    -- `∃ x y, x + x = y ∧ R 1 x y ∧ x ≠ y`, witnessed by `ε₀, ε₀·2 < c`.
    obtain ⟨t', ht', he⟩ := pull hR h1 h 2 0
      (.conj (.add 0 0 1) (.conj (.row 1 0 1) (.neg (.eqn 0 1))))
      (by simp [Matrix.inScope]) (fun _ => 0) (by intro i hi; omega)
      (fun i => if i.val = 0 then veblen 1 0 else veblen 1 0 + veblen 1 0)
      (by
        intro i
        by_cases hi : (i : ℕ) = 0
        · simp only [hi, if_true]; exact (lt_add_of_pos_right _ veblen_pos).trans hc
        · simp only [hi, if_false]; exact hc)
      (by
        simp only [Matrix.eval, env]
        simp [hD, h1, veblen_pos.ne'])
    simp only [Matrix.eval, env] at he
    obtain ⟨⟨_, hadd⟩, ⟨_, hrow⟩, hne'⟩ := he
    simp at hadd hrow hne'
    have hpos : 0 < t' 0 := by
      rw [pos_iff_ne_zero]; intro h0
      apply hne'; rw [← hadd, h0, add_zero]
    rw [← hadd] at hrow
    exact absurd (ht' _) (not_lt.2 (epsilon_zero_le_of_reach_double hR h1 hpos hrow))
  · rintro ⟨h1', h2'⟩
    exact row1_mono hR h1 hD h1' h2'

/-- Below `ε₀` the condition `γ ≤ ω^β` is automatic: the exact reach for every `γ ≠ 0`. -/
theorem reach_iff_dvd_below_eps (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {β γ : Ord} (hβ0 : β ≠ 0) (ha : ω ^ β < veblen 1 0)
    (hγ : γ ≠ 0) : R 1 (ω ^ β) (ω ^ β + γ) ↔ ω ^ γ ∣ β := by
  have hφ : ω ^ β < veblen ω 0 := ha.trans (veblen_zero_lt_veblen_zero.2 one_lt_omega0)
  by_cases hγa : γ ≤ ω ^ β
  · exact reach_iff_dvd hR h1 hal hβ0 hφ hγ hγa
  · have hγa' : ω ^ β < γ := not_le.1 hγa
    constructor
    · intro h
      have h2 := row1_mono hR h1 h le_self_add ((add_le_add_iff_left _).2 hγa'.le)
      exact absurd ha (not_lt.2 (epsilon_zero_le_of_reach_double hR h1
        (opow_pos _ omega0_pos) h2))
    · intro hd
      exact absurd ((right_le_opow γ one_lt_omega0).trans ((Ordinal.le_of_dvd hβ0 hd).trans
        (right_le_opow β one_lt_omega0))) (not_le.2 hγa')

/-- **`≤₁` from every point below `ε₀`, completely** (rows `0, 1`): for `a < ε₀`,
`a ≤₁ c` iff `c = a`, or `a = ω^β` (`β ≠ 0`) and `c = ω^β + γ` with `γ ≠ 0`, `ω^γ ∣ β`. -/
theorem reach_below_eps (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {a c : Ord} (ha : a < veblen 1 0) :
    R 1 a c ↔ a = c ∨ ∃ β γ : Ord, β ≠ 0 ∧ γ ≠ 0 ∧ a = ω ^ β ∧ c = ω ^ β + γ ∧ ω ^ γ ∣ β := by
  constructor
  · intro h
    rcases lt_or_eq_of_le (row_le hR one_pos h1 h) with hlt | heq
    · right
      have ha0 : a ≠ 0 := by rintro rfl; exact not_reach_zero hR h1 hlt h
      obtain h0 | ⟨β, rfl⟩ :=
        isPrincipal_add_iff_zero_or_omega0_opow.1 (principal_of_reach hR h1 h hlt)
      · exact absurd h0 ha0
      have hβ0 : β ≠ 0 := by
        rintro rfl
        exact not_succ_of_reach hR h1 h hlt 0 (by simp)
      have hc : ω ^ β + (c - ω ^ β) = c := Ordinal.add_sub_cancel_of_le hlt.le
      have hγ : c - ω ^ β ≠ 0 := by
        intro h0; rw [h0, add_zero] at hc; exact hlt.ne hc
      refine ⟨β, c - ω ^ β, hβ0, hγ, rfl, hc.symm, ?_⟩
      rw [← hc] at h
      exact (reach_iff_dvd_below_eps hR h1 hal hβ0 ha hγ).1 h
    · exact Or.inl heq
  · rintro (rfl | ⟨β, γ, hβ0, hγ, rfl, rfl, hd⟩)
    · exact row_refl hR one_pos h1 a
    · exact (reach_iff_dvd_below_eps hR h1 hal hβ0 ha hγ).2 hd

end LogicUnity.Lanes.OpusA3

#print axioms LogicUnity.Lanes.OpusA3.dvd_of_closed
#print axioms LogicUnity.Lanes.OpusA3.dvd_of_reach
#print axioms LogicUnity.Lanes.OpusA3.reach_iff_dvd
#print axioms LogicUnity.Lanes.OpusA3.canon_reach_iff_dvd
#print axioms LogicUnity.Lanes.OpusA3.reach_epsilon_zero_iff
#print axioms LogicUnity.Lanes.OpusA3.reach_iff_dvd_below_eps
#print axioms LogicUnity.Lanes.OpusA3.reach_below_eps
