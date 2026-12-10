import LogicUnity.Lanes.OpusA5.MultiBlock
import LogicUnity.Lanes.OpusA.ReachVeblen

/-!
# LogicUnity.Lanes.OpusA5.ReachVeblenUpper

Conjecture C2 of lane OpusA3, proved (rows `0, 1`): for every `k`, `φ(k+1, 0) ≤₁ φ(k+1,0)·(k+2)`,
hence `φ(k+1, 0)` is the least `a > 0` with `a ≤₁ a·(k+2)`.

The general statement (`reach_veblen`): for `ω^γ ∣ β`, `β ≠ 0`, `φ(m, β) < φ(ω, 0)`,
`φ(m,β) ≤₁ φ(m,β)·(m+1) + γ`.  Induction on `m`, inside on `γ`:
* `m = 0` is `reach_block` of lane OpusA3;
* `γ = 0`, `m+1`: `a = φ(m+1,β) = φ(m, a)` and `ω^a = a`, so the level-`m` statement at
  `(γ, β) = (a, a)` gives `a ≤₁ a·(m+1) + a = a·(m+2)`;
* `γ > 0`: `reach_multi` with `Q = φ(m+1, β')`, `β' < β` cofinal with `ω^d ∣ β'`.
-/

namespace LogicUnity.Lanes.OpusA5

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

theorem omega_opow_veblen_succ (m : ℕ) (β : Ord) :
    ω ^ veblen ((m + 1 : ℕ) : Ord) β = veblen ((m + 1 : ℕ) : Ord) β := by
  rw [← veblen_zero_apply]
  exact veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos m) β

theorem principal_veblen (m : ℕ) (β : Ord) :
    IsPrincipal (· + ·) (veblen (m : Ord) β) := by
  rcases m with _ | m
  · simpa [veblen_zero_apply] using isPrincipal_add_omega0_opow β
  · rw [← omega_opow_veblen_succ]; exact isPrincipal_add_omega0_opow _

/-- **Reach of `φ(m, β)`** (rows `0, 1`). -/
theorem reach_veblen (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) :
    ∀ (m : ℕ) (γ β : Ord), ω ^ γ ∣ β → β ≠ 0 → veblen (m : Ord) β < veblen ω 0 →
      R 1 (veblen (m : Ord) β) (veblen (m : Ord) β * ((m + 1 : ℕ) : Ord) + γ)
  | 0, γ, β, hdiv, hβ0, ha => by
    have := reach_block hR h1 hal γ β hdiv hβ0 (by simpa [veblen_zero_apply] using ha)
    simpa [veblen_zero_apply] using this
  | m + 1, γ, β, hdiv, hβ0, ha => by
    induction γ using Ordinal.induction generalizing β with
    | h γ IH =>
    set a := veblen ((m + 1 : ℕ) : Ord) β with ha_def
    have hfix : veblen (m : Ord) a = a :=
      veblen_veblen_of_lt (by exact_mod_cast Nat.lt_succ_self m) β
    have hωa : ω ^ a = a := omega_opow_veblen_succ m β
    -- base: `a ≤₁ a·(m+2)`
    have hbase : R 1 a (a * ((m + 1 + 1 : ℕ) : Ord)) := by
      have h := reach_veblen hR h1 hal m a a (by rw [hωa]) veblen_pos.ne' (by rw [hfix]; exact ha)
      rw [hfix] at h
      rwa [Nat.cast_succ (m + 1), mul_add_one]
    rcases eq_or_ne γ 0 with rfl | hγ0
    · simpa using hbase
    have hγ : 0 < γ := pos_iff_ne_zero.2 hγ0
    have h1γ : ω ∣ ω ^ γ := by simpa using opow_dvd_opow ω (Order.one_le_iff_pos.2 hγ)
    have hβ : IsSuccLimit β := isSuccLimit_iff_omega0_dvd.2 ⟨hβ0, h1γ.trans hdiv⟩
    have hγβ : γ ≤ β := (right_le_opow γ one_lt_omega0).trans (Ordinal.le_of_dvd hβ0 hdiv)
    have hγa : γ ≤ a := hγβ.trans (right_le_veblen _ _)
    refine reach_multi hR h1 hal (by omega) (principal_veblen (m + 1) β) ha.le hγ hγa ?_ ?_
    · intro d hd
      exact IH d hd β ((opow_dvd_opow ω hd.le).trans hdiv) hβ0 ha
    · intro η hη d hd
      obtain ⟨β₀, hβ₀, hηβ₀⟩ := ((isNormal_veblen _).lt_iff_exists_lt hβ).1 hη
      have hdiv1 : ω ^ (d + 1) ∣ β :=
        (opow_dvd_opow ω (Order.add_one_le_of_lt hd)).trans hdiv
      obtain ⟨β', hβ'1, hβ'2, hβ'3⟩ := exists_mid hβ₀ hdiv1
      have hβ'0 : β' ≠ 0 := fun h0 => not_lt_zero (h0 ▸ hβ'1)
      have hQa : veblen ((m + 1 : ℕ) : Ord) β' < a := veblen_lt_veblen_iff_right.2 hβ'2
      refine ⟨veblen ((m + 1 : ℕ) : Ord) β',
        hηβ₀.trans (veblen_lt_veblen_iff_right.2 hβ'1), hQa, principal_veblen (m + 1) β', ?_⟩
      exact IH d hd β' hβ'3 hβ'0 (hQa.trans ha)

/-- **`φ(k+1, 0) ≤₁ φ(k+1, 0)·(k+2)`** (rows `0, 1`). -/
theorem reach_veblen_zero_mul (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) (k : ℕ) :
    R 1 (veblen ((k + 1 : ℕ) : Ord) 0) (veblen ((k + 1 : ℕ) : Ord) 0 * ((k + 2 : ℕ) : Ord)) := by
  set a := veblen ((k + 1 : ℕ) : Ord) 0
  have hfix : veblen (k : Ord) a = a :=
    veblen_veblen_of_lt (by exact_mod_cast Nat.lt_succ_self k) 0
  have ha : a < veblen ω 0 := veblen_zero_lt_veblen_zero.2 (nat_lt_omega0 _)
  have h := reach_veblen hR h1 hal k a a (by rw [omega_opow_veblen_succ]) veblen_pos.ne'
    (by rw [hfix]; exact ha)
  rw [hfix] at h
  rwa [show ((k + 2 : ℕ) : Ord) = ((k + 1 : ℕ) : Ord) + 1 by push_cast; rw [add_assoc, one_add_one_eq_two], mul_add_one]

/-- **Conjecture C2, proved**: `φ(k+1, 0)` is the least `a > 0` with `a ≤₁ a·(k+2)`
(rows `0, 1`). -/
theorem isLeast_reach_mul (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) (k : ℕ) :
    IsLeast {a : Ord | 0 < a ∧ R 1 a (a * ((k + 2 : ℕ) : Ord))} (veblen ((k + 1 : ℕ) : Ord) 0) :=
  ⟨⟨veblen_pos, reach_veblen_zero_mul hR h1 hal k⟩,
    fun _ ⟨ha, hr⟩ => veblen_zero_le_of_reach_mul hR h1 k ha hr⟩

/-- The canonical relation of N27, unconditionally. -/
theorem canon_isLeast_reach_mul (k : ℕ) :
    IsLeast {a : Ord | 0 < a ∧ Proofs.N27.canon (· ≤ 1) true 1 a (a * ((k + 2 : ℕ) : Ord))}
      (veblen ((k + 1 : ℕ) : Ord) 0) :=
  isLeast_reach_mul (Proofs.N27.presents_canon _ _) (by decide) (fun _ h => h) k

/-- Goal 1 instance: `φ(2,0) ≤₁ φ(2,0)·3`, and `φ(2,0)` is least. -/
theorem isLeast_reach_triple (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) :
    IsLeast {a : Ord | 0 < a ∧ R 1 a (a * 3)} (veblen 2 0) := by
  simpa using isLeast_reach_mul hR h1 hal 1

end LogicUnity.Lanes.OpusA5

#print axioms LogicUnity.Lanes.OpusA5.reach_multi
#print axioms LogicUnity.Lanes.OpusA5.reach_veblen
#print axioms LogicUnity.Lanes.OpusA5.reach_veblen_zero_mul
#print axioms LogicUnity.Lanes.OpusA5.isLeast_reach_mul
#print axioms LogicUnity.Lanes.OpusA5.canon_isLeast_reach_mul
#print axioms LogicUnity.Lanes.OpusA5.isLeast_reach_triple
