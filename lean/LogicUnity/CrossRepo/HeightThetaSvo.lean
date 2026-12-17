import LogicUnity.CrossRepo.Wilken2021R2Bridge
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import LogicUnity.CrossRepo.RoadmapHeight
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.FixedPoint
import R1Calculator

/-!
# HEIGHT: Exact `ϑ²₁` up to `Ω₁^(Ω₁)`, Finitary Veblen Bounds on `ϑ²₀`, and `ϑ²₀(Ω₁^ω) = smallVeblenOrdinal ≤ coreBound`

Advances `ROADMAP.md` active target **HEIGHT** (`coreBound = Wilken2021.oneInf stdΩ`
via `RoadmapHeight.internal_test`), continuing from `2026-12-17-HeightThetaGammaZero.lean`:

1. **Exact level-1 collapse `theta stdΩ 2 1` up to `Ω₁^(Ω₁)`:**
   - `theta_std_two_one_formula`: `∀ γ < Ω₁, ∀ α < Ω₁, theta stdΩ 2 1 (Ω₁ * γ + α) = Ω₁ ^ (1 + γ) * ω ^ α`.
   - `theta_std_two_one_mul_nat`: `∀ n : ℕ, theta stdΩ 2 1 (Ω₁ * n) = Ω₁ ^ (n + 1)`.
   - `theta_std_two_one_mul_omega`: `theta stdΩ 2 1 (Ω₁ * ω) = Ω₁ ^ ω`.
   - `theta_std_two_one_sq`: `theta stdΩ 2 1 (Ω₁ * Ω₁) = Ω₁ ^ Ω₁`, hence
     `bigTheta stdΩ 2 3 1 = Ω₁ ^ Ω₁`.
   - `theta_std_two_one_lt_opow_omega_iff`: `theta stdΩ 2 1 ξ < Ω₁ ^ ω ↔ ξ < Ω₁ * ω`.
2. **Base-`Ω₁` polynomials and `PolyLt` hull invariant:**
   - `poly l y` for finite lists `l : List Ordinal.{0}` and `y : Ordinal.{0}`, with
     uniqueness, lexicographic order, addition closure, and hull membership.
   - `polyLt_of_hull`: for any `B` with `0 < B`, `IsPrincipal (· + ·) B`, `ω ^ B = B`,
     and `B`-closure of `theta stdΩ 2 0` below `A`, every `x ∈ C stdΩ 2 0 A B` below `Ω₁ ^ ω`
     has all base-`Ω₁` coefficients `< B`.
3. **Uniform finitary Veblen bounds and exact Small Veblen Ordinal collapse:**
   - `V_le_theta_poly`: `V (ω ^ ·) l x ≤ theta stdΩ 2 0 (poly l x)` for all `l, x` `< Ω₁`.
   - `theta_poly_le_V_succ`: `theta stdΩ 2 0 (poly l x) ≤ V (ω ^ ·) l (x + 1)` for all `l, x` `< Ω₁`.
   - `theta_std_two_zero_opow_nat`: `∀ d : ℕ, theta stdΩ 2 0 (Ω₁ ^ (d + 1)) = svoStep d`.
   - `theta_std_two_zero_opow_omega`: `theta stdΩ 2 0 (Ω₁ ^ ω) = smallVeblenOrdinal`.
4. **`HEIGHT` bridge:**
   - `theta_std_two_zero_opow_omega_le_coreBound`: `theta stdΩ 2 0 (Ω₁ ^ ω) ≤ coreBound`.
   - `stops_theta_opow_omega`: `RoadmapHeight.Stops R (theta stdΩ 2 0 (Ω₁ ^ ω))`.
   - `svo_lt_bigTheta_three`: `smallVeblenOrdinal < bigTheta stdΩ 2 3 0 < thetaSup stdΩ 2 0 < oneInf stdΩ`.
5. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightThetaSvo

open Classical Ordinal Cardinal Set
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.Lanes.AstraA6 (finiteVeblen leadingCoordinates smallVeblenOrdinal
  mem_range_finiteVeblen_leading finiteVeblen_block)
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V W LexLt V_nil V_cons V_props V_normal V_pos
  V_zeros V_allzero V_pad V_append W_props sec_props sec_zero base_fixes coord_le arg_le
  lex_trichotomy lt_of_lex V_lead_eq svoStep svo_eq_iSup one_lt_svoStep V_lt_svoStep V_lt_svo)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal (sec_normal sec_pos sec_diag_normal
  smallVeblenOrdinal_le_canonicalAnswer)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedOrderType_le_coreBound)
open scoped Ordinal

abbrev O := Ordinal.{0}
local notation "Ω₁" => stdΩ 1
local notation "Ω₂" => stdΩ 2

private theorem opow_normal : Order.IsNormal (fun x : O => ω ^ x) := isNormal_opow one_lt_omega0
private theorem opow_pos0 : (0 : O) < (fun x : O => ω ^ x) 0 := by simp

/-! ### 1. Cardinal closure and `Ω₁` arithmetic -/

theorem omega0_lt_Ω₁ : (ω : O) < Ω₁ := by
  rw [← stdLadder.card_ord 0, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]
  exact stdLadder.aleph0_lt 0

theorem one_lt_Ω₁ : (1 : O) < Ω₁ :=
  one_lt_omega0.trans omega0_lt_Ω₁

theorem Ω₁_pos : (0 : O) < Ω₁ := zero_lt_one.trans one_lt_Ω₁

theorem Ω₁_lt_Ω₂ : Ω₁ < Ω₂ := stdLadder.lt_succ 1

theorem Ω₁_principal_add : IsPrincipal (· + ·) Ω₁ := stdLadder.principal 1

theorem Ω₁_isSuccLimit : Order.IsSuccLimit Ω₁ := by
  rw [← stdLadder.card_ord 0]
  exact Cardinal.isSuccLimit_ord (stdLadder.regular 0).aleph0_le

theorem mul_lt_Ω₁ {a b : O} (ha : a < Ω₁) (hb : b < Ω₁) : a * b < Ω₁ := by
  have := isPrincipal_mul_ord (stdLadder.regular 0).aleph0_le
    (by rw [stdLadder.card_ord 0]; exact ha)
    (by rw [stdLadder.card_ord 0]; exact hb)
  simpa [stdLadder.card_ord 0] using this

theorem opow_omega_lt_Ω₁ {α : O} (h : α < Ω₁) : ω ^ α < Ω₁ := by
  have := isPrincipal_opow_ord (stdLadder.regular 0).aleph0_le
    (by rw [stdLadder.card_ord 0]; exact omega0_lt_Ω₁)
    (by rw [stdLadder.card_ord 0]; exact h)
  simpa [stdLadder.card_ord 0] using this

theorem opow_lt_Ω₂ {a b : O} (ha : a < Ω₂) (hb : b < Ω₂) : a ^ b < Ω₂ := by
  have := isPrincipal_opow_ord (stdLadder.regular 1).aleph0_le
    (by rw [stdLadder.card_ord 1]; exact ha)
    (by rw [stdLadder.card_ord 1]; exact hb)
  simpa [stdLadder.card_ord 1] using this

theorem mul_lt_Ω₂ {a b : O} (ha : a < Ω₂) (hb : b < Ω₂) : a * b < Ω₂ := by
  have := isPrincipal_mul_ord (stdLadder.regular 1).aleph0_le
    (by rw [stdLadder.card_ord 1]; exact ha)
    (by rw [stdLadder.card_ord 1]; exact hb)
  simpa [stdLadder.card_ord 1] using this

theorem omega0_opow_Ω₁ : (ω : O) ^ Ω₁ = Ω₁ := by
  apply le_antisymm
  · rw [opow_normal.apply_of_isSuccLimit Ω₁_isSuccLimit]
    exact Ordinal.iSup_le fun ⟨a, ha⟩ => (opow_omega_lt_Ω₁ ha).le
  · exact opow_normal.strictMono.le_apply

theorem Ω₁_opow_mul_omega_eq (γ α : O) : Ω₁ ^ γ * ω ^ α = ω ^ (Ω₁ * γ + α) := by
  conv_lhs => rw [← omega0_opow_Ω₁]
  rw [← Ordinal.opow_mul, ← Ordinal.opow_add]

theorem Ω₁_opow_principal_add (γ α : O) : IsPrincipal (· + ·) (Ω₁ ^ γ * ω ^ α) := by
  rw [Ω₁_opow_mul_omega_eq]
  exact isPrincipal_add_omega0_opow _

theorem Ω₁_opow_pos (γ : O) : (0 : O) < Ω₁ ^ γ :=
  Ordinal.opow_pos γ Ω₁_pos

theorem mul_omega_le_of_principal_add {x y : O}
    (hy : IsPrincipal (· + ·) y) (hxy : x < y) : x * ω ≤ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hypos : 0 < y := (zero_le (a := x)).trans_lt hxy
  have hmul : ∀ n : ℕ, x * n < y := by
    intro n
    induction n with
    | zero => simpa using hypos
    | succ n ih =>
      rw [Nat.cast_succ, mul_add_one]
      exact hy ih hxy
  rw [(isNormal_mul_right (pos_iff_ne_zero.mpr hx)).apply_of_isSuccLimit isSuccLimit_omega0]
  refine Ordinal.iSup_le fun ⟨a, ha⟩ => ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
  exact (hmul n).le

/-! ### 2. Exact level-1 collapse `theta stdΩ 2 1` up to `Ω₁ ^ Ω₁` -/

theorem mul_add_div_eq {a b c : O} (hc : c < a) : (a * b + c) / a = b := by
  have ha : a ≠ 0 := ((zero_le (a := c)).trans_lt hc).ne'
  rw [Ordinal.mul_add_div _ ha, Ordinal.div_eq_zero_of_lt hc, add_zero]

theorem mul_add_mod_eq {a b c : O} (hc : c < a) : (a * b + c) % a = c := by
  rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hc]

theorem theta_std_two_one_lt_Ω₂ {ξ : O} (hξ : ξ < Ω₂) : theta stdΩ 2 1 ξ < Ω₂ :=
  theta_lt_of_lt (m := 1) (n := 2) (by omega) stdLadder hξ

theorem theta_std_two_one_formula :
    ∀ η < Ω₁ * Ω₁, theta stdΩ 2 1 η = Ω₁ ^ (1 + η / Ω₁) * ω ^ (η % Ω₁) := by
  intro η hη
  induction η using Ordinal.lt_wf.induction with
  | h η ih =>
    set γ := η / Ω₁ with hγ_def
    set α := η % Ω₁ with hα_def
    have hη_eq : Ω₁ * γ + α = η := Ordinal.div_add_mod η Ω₁
    have hα_lt : α < Ω₁ := Ordinal.mod_lt η Ω₁_pos.ne'
    have hγ_lt : γ < Ω₁ := (Ordinal.lt_mul_iff_div_lt Ω₁_pos.ne').mp hη
    have hval_lt : Ω₁ ^ (1 + γ) * ω ^ α < Ω₂ :=
      mul_lt_Ω₂ (opow_lt_Ω₂ Ω₁_lt_Ω₂
        (stdLadder.principal 2 (one_lt_Ω₁.trans Ω₁_lt_Ω₂) (hγ_lt.trans Ω₁_lt_Ω₂)))
        ((opow_omega_lt_Ω₁ hα_lt).trans Ω₁_lt_Ω₂)
    have hupper : theta stdΩ 2 1 η ≤ Ω₁ ^ (1 + γ) * ω ^ α := by
      have hΩ₁_le : Ω₁ ≤ Ω₁ ^ (1 + γ) * ω ^ α := by
        calc Ω₁ = Ω₁ ^ (1 : O) * ω ^ (0 : O) := by simp
          _ ≤ Ω₁ ^ (1 + γ) * ω ^ α :=
            mul_le_mul' (Ordinal.opow_le_opow_right Ω₁_pos le_self_add)
              (Ordinal.opow_le_opow_right omega0_pos (zero_le (a := α)))
      have hcl : ∀ x, C stdΩ 2 1 η (Ω₁ ^ (1 + γ) * ω ^ α) x → x < Ω₁ ^ (1 + γ) * ω ^ α := by
        intro x hx
        induction hx with
        | lowΩ h => exact h.trans_le hΩ₁_le
        | lowβ h => exact h
        | add _ _ ih1 ih2 => exact Ω₁_opow_principal_add (1 + γ) α ih1 ih2
        | high hm hk _ _ => omega
        | @self ξ hξ _ _ =>
          rw [ih ξ hξ (hξ.trans hη)]
          rw [Ω₁_opow_mul_omega_eq, Ω₁_opow_mul_omega_eq]
          apply opow_normal.strictMono
          have hξ_eq : Ω₁ * (ξ / Ω₁) + ξ % Ω₁ = ξ := Ordinal.div_add_mod ξ Ω₁
          have hξm : ξ % Ω₁ < Ω₁ := Ordinal.mod_lt ξ Ω₁_pos.ne'
          rcases lt_trichotomy (ξ / Ω₁) γ with hlt | heq | hgt
          · have h1 : 1 + ξ / Ω₁ < 1 + γ := add_lt_add_right hlt 1
            calc Ω₁ * (1 + ξ / Ω₁) + ξ % Ω₁
                < Ω₁ * (1 + ξ / Ω₁) + Ω₁ := add_lt_add_right hξm _
              _ = Ω₁ * (1 + ξ / Ω₁ + 1) := by rw [mul_add_one]
              _ ≤ Ω₁ * (1 + γ) := mul_le_mul_right (Order.add_one_le_of_lt h1) Ω₁
              _ ≤ Ω₁ * (1 + γ) + α := le_self_add
          · have hmod : ξ % Ω₁ < α := by
              have : Ω₁ * γ + ξ % Ω₁ < Ω₁ * γ + α := by
                rw [hη_eq, ← heq, hξ_eq]; exact hξ
              exact lt_of_add_lt_add_left this
            rw [heq]
            exact add_lt_add_right hmod _
          · exfalso
            have : η < ξ := by
              calc η = Ω₁ * γ + α := hη_eq.symm
                _ < Ω₁ * γ + Ω₁ := add_lt_add_right hα_lt _
                _ = Ω₁ * (γ + 1) := by rw [mul_add_one]
                _ ≤ Ω₁ * (ξ / Ω₁) := mul_le_mul_right (Order.add_one_le_of_lt hgt) Ω₁
                _ ≤ Ω₁ * (ξ / Ω₁) + ξ % Ω₁ := le_self_add
                _ = ξ := hξ_eq
            exact hξ.not_ge this.le
      have hη_lt_val : η < Ω₁ ^ (1 + γ) * ω ^ α := by
        rcases eq_or_ne γ 0 with hγ0 | hγ0
        · have hηα : η = α := by rw [← hη_eq, hγ0]; simp
          rw [hηα]
          exact hα_lt.trans_le hΩ₁_le
        · have h2 : (2 : O) ≤ 1 + γ := by
            have h1γ : (1 : O) ≤ γ := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hγ0)
            simpa [one_add_one_eq_two] using add_le_add_right h1γ 1
          have hsq : Ω₁ * Ω₁ = Ω₁ ^ (2 : O) := by
            rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
          have hone : (1 : O) ≤ ω ^ α := by
            simpa using Ordinal.opow_le_opow_right omega0_pos (zero_le (a := α))
          calc η < Ω₁ * Ω₁ := hη
            _ = Ω₁ ^ (2 : O) := hsq
            _ ≤ Ω₁ ^ (1 + γ) := Ordinal.opow_le_opow_right Ω₁_pos h2
            _ ≤ Ω₁ ^ (1 + γ) * ω ^ α := le_mul_of_one_le_right (zero_le (a := _)) hone
      exact theta_le_of_candidate (by omega)
        ⟨hval_lt, fun x hx _ => hcl x hx, Hull.lowβ hη_lt_val⟩
    have hlower : Ω₁ ^ (1 + γ) * ω ^ α ≤ theta stdΩ 2 1 η := by
      have hθ_lt : theta stdΩ 2 1 η < Ω₂ :=
        theta_std_two_one_lt_Ω₂ (hη.trans (mul_lt_Ω₂ Ω₁_lt_Ω₂ Ω₁_lt_Ω₂))
      have hθ_prin : IsPrincipal (· + ·) (theta stdΩ 2 1 η) :=
        theta_principal (by omega) stdLadder
      have hstep : ∀ ξ < η, theta stdΩ 2 1 ξ < theta stdΩ 2 1 η := fun ξ hξ =>
        theta_lt_theta (by omega) hξ hθ_lt (Hull.lowβ (hξ.trans (lt_theta (by omega) stdLadder
          (hη.trans (mul_lt_Ω₂ Ω₁_lt_Ω₂ Ω₁_lt_Ω₂)))))
          (theta_std_two_one_lt_Ω₂ (hξ.trans (hη.trans (mul_lt_Ω₂ Ω₁_lt_Ω₂ Ω₁_lt_Ω₂))))
      rcases Ordinal.zero_or_succ_or_isSuccLimit α with hα0 | ⟨α', hα'⟩ | hαlim
      · rw [hα0, Ordinal.opow_zero, mul_one]
        rcases Ordinal.zero_or_succ_or_isSuccLimit γ with hγ0 | ⟨γ', hγ'⟩ | hγlim
        · rw [hγ0, add_zero, Ordinal.opow_one]
          exact Omega_le_theta (by omega) stdLadder
        · rw [← hγ', Order.succ_eq_add_one, ← add_assoc, Ordinal.opow_add, Ordinal.opow_one]
          conv_lhs => arg 2; rw [← omega0_opow_Ω₁]
          change ((fun x => Ω₁ ^ (1 + γ') * x) ∘ fun x => ω ^ x) Ω₁ ≤ _
          rw [((isNormal_mul_right (Ω₁_opow_pos _)).comp opow_normal).apply_of_isSuccLimit
            Ω₁_isSuccLimit]
          refine Ordinal.iSup_le fun ⟨δ, hδ⟩ => ?_
          have hξ_lt : Ω₁ * γ' + δ < η := by
            rw [← hη_eq, hα0, add_zero, ← hγ', Order.succ_eq_add_one, mul_add_one]
            exact add_lt_add_right hδ _
          have h1 := ih (Ω₁ * γ' + δ) hξ_lt (hξ_lt.trans hη)
          rw [mul_add_div_eq hδ, mul_add_mod_eq hδ] at h1
          exact (h1 ▸ hstep _ hξ_lt).le
        · change ((fun x => Ω₁ ^ x) ∘ fun x => 1 + x) γ ≤ _
          rw [((isNormal_opow one_lt_Ω₁).comp (isNormal_add_right 1)).apply_of_isSuccLimit hγlim]
          refine Ordinal.iSup_le fun ⟨γ', hγ'⟩ => ?_
          have hξ_lt : Ω₁ * γ' < η := by
            rw [← hη_eq, hα0, add_zero]
            exact mul_lt_mul_of_pos_left hγ' Ω₁_pos
          have h1 := ih (Ω₁ * γ') hξ_lt (hξ_lt.trans hη)
          rw [Ordinal.mul_div_cancel _ Ω₁_pos.ne', Ordinal.mul_mod, Ordinal.opow_zero, mul_one] at h1
          exact (h1 ▸ hstep _ hξ_lt).le
      · rw [← hα', Order.succ_eq_add_one, Ordinal.opow_add _ α' 1, Ordinal.opow_one, ← mul_assoc]
        have hξ_lt : Ω₁ * γ + α' < η := by
          rw [← hη_eq, ← hα', Order.succ_eq_add_one]
          exact add_lt_add_right (lt_add_one α') _
        have hα'_lt : α' < Ω₁ := (Order.lt_succ α').trans (hα'.symm ▸ hα_lt)
        have h1 := ih (Ω₁ * γ + α') hξ_lt (hξ_lt.trans hη)
        rw [mul_add_div_eq hα'_lt, mul_add_mod_eq hα'_lt] at h1
        exact mul_omega_le_of_principal_add hθ_prin (h1 ▸ hstep _ hξ_lt)
      · change ((fun x => Ω₁ ^ (1 + γ) * x) ∘ fun x => ω ^ x) α ≤ _
        rw [((isNormal_mul_right (Ω₁_opow_pos _)).comp opow_normal).apply_of_isSuccLimit hαlim]
        refine Ordinal.iSup_le fun ⟨α', hα'⟩ => ?_
        have hξ_lt : Ω₁ * γ + α' < η := by
          rw [← hη_eq]
          exact add_lt_add_right hα' _
        have hα'_lt : α' < Ω₁ := hα'.trans hα_lt
        have h1 := ih (Ω₁ * γ + α') hξ_lt (hξ_lt.trans hη)
        rw [mul_add_div_eq hα'_lt, mul_add_mod_eq hα'_lt] at h1
        exact (h1 ▸ hstep _ hξ_lt).le
    exact le_antisymm hupper hlower

theorem theta_std_two_one_mul_add {γ α : O} (hγ : γ < Ω₁) (hα : α < Ω₁) :
    theta stdΩ 2 1 (Ω₁ * γ + α) = Ω₁ ^ (1 + γ) * ω ^ α := by
  have hlt : Ω₁ * γ + α < Ω₁ * Ω₁ := by
    calc Ω₁ * γ + α < Ω₁ * γ + Ω₁ := add_lt_add_right hα _
      _ = Ω₁ * (γ + 1) := by rw [mul_add_one]
      _ < Ω₁ * Ω₁ := mul_lt_mul_of_pos_left (stdLadder.add_one_lt hγ) Ω₁_pos
  rw [theta_std_two_one_formula _ hlt, mul_add_div_eq hα, mul_add_mod_eq hα]

theorem theta_std_two_one_mul_nat (n : ℕ) :
    theta stdΩ 2 1 (Ω₁ * (n : O)) = Ω₁ ^ ((n + 1 : ℕ) : O) := by
  have hn : (n : O) < Ω₁ := (Ordinal.natCast_lt_omega0 n).trans omega0_lt_Ω₁
  have h := theta_std_two_one_mul_add hn Ω₁_pos
  simp only [add_zero, Ordinal.opow_zero, mul_one] at h
  rw [h, Nat.cast_add, Nat.cast_one]
  congr 1
  exact_mod_cast Nat.add_comm 1 n

theorem theta_std_two_one_mul_omega :
    theta stdΩ 2 1 (Ω₁ * ω) = Ω₁ ^ (ω : O) := by
  have h := theta_std_two_one_mul_add omega0_lt_Ω₁ Ω₁_pos
  simp only [add_zero, Ordinal.opow_zero, mul_one] at h
  rw [h, Ordinal.one_add_omega0]

theorem theta_std_two_one_sq :
    theta stdΩ 2 1 (Ω₁ * Ω₁) = Ω₁ ^ Ω₁ := by
  have hsq_lt : Ω₁ * Ω₁ < Ω₂ := mul_lt_Ω₂ Ω₁_lt_Ω₂ Ω₁_lt_Ω₂
  have hval_lt : Ω₁ ^ Ω₁ < Ω₂ := opow_lt_Ω₂ Ω₁_lt_Ω₂ Ω₁_lt_Ω₂
  have hsq_lt_val : Ω₁ * Ω₁ < Ω₁ ^ Ω₁ := by
    have h2 : (2 : O) < Ω₁ := (Ordinal.natCast_lt_omega0 2).trans omega0_lt_Ω₁
    calc Ω₁ * Ω₁ = Ω₁ ^ (2 : O) := by
          rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
      _ < Ω₁ ^ Ω₁ := (isNormal_opow one_lt_Ω₁).strictMono h2
  have hΩ₁_le : Ω₁ ≤ Ω₁ ^ Ω₁ := by
    simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right Ω₁_pos one_lt_Ω₁.le
  have hprin : IsPrincipal (· + ·) (Ω₁ ^ Ω₁) := by
    simpa [Ordinal.opow_zero, mul_one] using Ω₁_opow_principal_add Ω₁ 0
  have hclosed : ∀ x, C stdΩ 2 1 (Ω₁ * Ω₁) (Ω₁ ^ Ω₁) x → x < Ω₁ ^ Ω₁ := by
    intro x hx
    induction hx with
    | lowΩ h => exact h.trans_le hΩ₁_le
    | lowβ h => exact h
    | add _ _ ih1 ih2 => exact hprin ih1 ih2
    | high hm hk _ _ => omega
    | @self ξ hξ _ _ =>
      rw [theta_std_two_one_formula ξ hξ]
      have hγ : ξ / Ω₁ < Ω₁ := (Ordinal.lt_mul_iff_div_lt Ω₁_pos.ne').mp hξ
      have hα : ξ % Ω₁ < Ω₁ := Ordinal.mod_lt ξ Ω₁_pos.ne'
      have h1γ : 1 + ξ / Ω₁ < Ω₁ := Ω₁_principal_add one_lt_Ω₁ hγ
      calc Ω₁ ^ (1 + ξ / Ω₁) * ω ^ (ξ % Ω₁)
          < Ω₁ ^ (1 + ξ / Ω₁) * Ω₁ := mul_lt_mul_of_pos_left (opow_omega_lt_Ω₁ hα) (Ω₁_opow_pos _)
        _ = Ω₁ ^ (1 + ξ / Ω₁ + 1) := (Ordinal.opow_succ Ω₁ _).symm
        _ < Ω₁ ^ Ω₁ := (isNormal_opow one_lt_Ω₁).strictMono (stdLadder.add_one_lt h1γ)
  have hupper : theta stdΩ 2 1 (Ω₁ * Ω₁) ≤ Ω₁ ^ Ω₁ :=
    theta_le_of_candidate (by omega) ⟨hval_lt, fun x hx _ => hclosed x hx, Hull.lowβ hsq_lt_val⟩
  have hlower : Ω₁ ^ Ω₁ ≤ theta stdΩ 2 1 (Ω₁ * Ω₁) := by
    have hθ_lt : theta stdΩ 2 1 (Ω₁ * Ω₁) < Ω₂ := theta_std_two_one_lt_Ω₂ hsq_lt
    rw [(isNormal_opow one_lt_Ω₁).apply_of_isSuccLimit Ω₁_isSuccLimit]
    refine Ordinal.iSup_le fun ⟨γ, hγ⟩ => ?_
    have hξ_lt : Ω₁ * γ < Ω₁ * Ω₁ := mul_lt_mul_of_pos_left hγ Ω₁_pos
    have h1 := theta_std_two_one_mul_add hγ Ω₁_pos
    simp only [add_zero, Ordinal.opow_zero, mul_one] at h1
    have hle : Ω₁ ^ γ ≤ Ω₁ ^ (1 + γ) := Ordinal.opow_le_opow_right Ω₁_pos le_add_self
    have hst : theta stdΩ 2 1 (Ω₁ * γ) < theta stdΩ 2 1 (Ω₁ * Ω₁) :=
      theta_lt_theta (by omega) hξ_lt hθ_lt
        (Hull.lowβ (hξ_lt.trans (lt_theta (by omega) stdLadder hsq_lt)))
        (theta_std_two_one_lt_Ω₂ (hξ_lt.trans hsq_lt))
    exact hle.trans (h1 ▸ hst.le)
  exact le_antisymm hupper hlower

theorem bigTheta_std_two_three_one : bigTheta stdΩ 2 3 1 = Ω₁ ^ Ω₁ := by
  rw [bigTheta_top (by omega)]
  change theta stdΩ 2 1 (theta stdΩ 2 1 (theta stdΩ 2 1 0)) = Ω₁ ^ Ω₁
  have h0 : theta stdΩ 2 1 0 = Ω₁ := theta_zero (by omega) stdLadder
  have h1 : theta stdΩ 2 1 Ω₁ = Ω₁ * Ω₁ := by
    have h := theta_std_two_one_mul_nat 1
    simpa [mul_one, ← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one] using h
  rw [h0, h1, theta_std_two_one_sq]

theorem theta_std_two_one_lt_opow_omega_iff (ξ : O) :
    theta stdΩ 2 1 ξ < Ω₁ ^ (ω : O) ↔ ξ < Ω₁ * ω := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with rfl | hgt
    · rw [theta_std_two_one_mul_omega] at hlt
      exact lt_irrefl _ hlt
    · have hθ_lt : theta stdΩ 2 1 ξ < Ω₂ :=
        hlt.trans (opow_lt_Ω₂ Ω₁_lt_Ω₂ (omega0_lt_Ω₁.trans Ω₁_lt_Ω₂))
      have h1_lt : (1 : O) < ξ := by
        have : (1 : O) < Ω₁ * ω :=
          one_lt_Ω₁.trans (lt_mul_of_one_lt_right Ω₁_pos one_lt_omega0)
        exact this.trans hgt
      have hmem_mw : C stdΩ 2 1 ξ (theta stdΩ 2 1 ξ) (Ω₁ * ω) := by
        have h1 : theta stdΩ 2 1 1 = Ω₁ * ω := theta_one (by omega) stdLadder
        rw [← h1]
        exact Hull.self h1_lt (Hull.lowΩ one_lt_Ω₁)
      have hst : theta stdΩ 2 1 (Ω₁ * ω) < theta stdΩ 2 1 ξ :=
        theta_lt_theta (by omega) hgt hθ_lt hmem_mw
          (theta_std_two_one_lt_Ω₂ (mul_lt_Ω₂ Ω₁_lt_Ω₂ (omega0_lt_Ω₁.trans Ω₁_lt_Ω₂)))
      rw [theta_std_two_one_mul_omega] at hst
      exact (hlt.trans hst).false
  · intro hlt
    have hsq : Ω₁ * ω < Ω₁ * Ω₁ := mul_lt_mul_of_pos_left omega0_lt_Ω₁ Ω₁_pos
    rw [theta_std_two_one_formula ξ (hlt.trans hsq)]
    have hγ : ξ / Ω₁ < ω := (Ordinal.lt_mul_iff_div_lt Ω₁_pos.ne').mp hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hγ
    have hα : ξ % Ω₁ < Ω₁ := Ordinal.mod_lt ξ Ω₁_pos.ne'
    calc Ω₁ ^ (1 + ξ / Ω₁) * ω ^ (ξ % Ω₁)
        < Ω₁ ^ (1 + ξ / Ω₁) * Ω₁ := mul_lt_mul_of_pos_left (opow_omega_lt_Ω₁ hα) (Ω₁_opow_pos _)
      _ = Ω₁ ^ (1 + ξ / Ω₁ + 1) := (Ordinal.opow_succ Ω₁ _).symm
      _ < Ω₁ ^ (ω : O) := by
          apply (isNormal_opow one_lt_Ω₁).strictMono
          rw [hn]
          exact_mod_cast Ordinal.natCast_lt_omega0 (1 + n + 1)

/-! ### 3. Base-`Ω₁` polynomials and `PolyLt` hull invariant -/

/-- Base-`Ω₁` polynomial `∑_{i=1}^k Ω₁^i * a_i + y` for `l = [a_k, ..., a_1]`. -/
noncomputable def poly : List O → O → O
  | [], y => y
  | a :: l, y => Ω₁ ^ (l.length + 1 : O) * a + poly l y

theorem poly_nil (y : O) : poly [] y = y := rfl

theorem poly_cons (a : O) (l : List O) (y : O) :
    poly (a :: l) y = Ω₁ ^ (l.length + 1 : O) * a + poly l y := rfl

theorem poly_zero_cons (l : List O) (y : O) : poly (0 :: l) y = poly l y := by
  simp [poly]

theorem poly_pad (k : ℕ) (l : List O) (y : O) :
    poly (List.replicate k 0 ++ l) y = poly l y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, poly_zero_cons, ih]

theorem poly_allzero {l : List O} (h : ∀ c ∈ l, c = 0) (y : O) : poly l y = y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [poly_cons, h a (by simp), mul_zero, zero_add]
    exact ih (fun c hc => h c (by simp [hc]))

theorem poly_lt_opow {l : List O} {y : O}
    (hl : ∀ c ∈ l, c < Ω₁) (hy : y < Ω₁) : poly l y < Ω₁ ^ (l.length + 1 : O) := by
  induction l with
  | nil => simpa [poly] using hy
  | cons a l ih =>
    rw [poly_cons, List.length_cons]
    have ha : a < Ω₁ := hl a (by simp)
    have hrest : poly l y < Ω₁ ^ (l.length + 1 : O) := ih (fun c hc => hl c (by simp [hc]))
    calc Ω₁ ^ (l.length + 1 : O) * a + poly l y
        < Ω₁ ^ (l.length + 1 : O) * a + Ω₁ ^ (l.length + 1 : O) := add_lt_add_right hrest _
      _ = Ω₁ ^ (l.length + 1 : O) * (a + 1) := by rw [mul_add_one]
      _ < Ω₁ ^ (l.length + 1 : O) * Ω₁ :=
          mul_lt_mul_of_pos_left (stdLadder.add_one_lt ha) (Ω₁_opow_pos _)
      _ = Ω₁ ^ ((l.length + 1 : O) + 1) := (Ordinal.opow_succ Ω₁ _).symm
      _ = Ω₁ ^ ((l.length + 1 : ℕ) + 1 : O) := by push_cast; rfl

theorem poly_lt_opow_omega {l : List O} {y : O}
    (hl : ∀ c ∈ l, c < Ω₁) (hy : y < Ω₁) : poly l y < Ω₁ ^ (ω : O) := by
  refine (poly_lt_opow hl hy).trans ((isNormal_opow one_lt_Ω₁).strictMono ?_)
  exact_mod_cast Ordinal.natCast_lt_omega0 (l.length + 1)

theorem poly_eq_iff : ∀ {l₁ l₂ : List O}, l₁.length = l₂.length →
    ∀ {y₁ y₂ : O}, (∀ c ∈ l₁, c < Ω₁) → (∀ c ∈ l₂, c < Ω₁) → y₁ < Ω₁ → y₂ < Ω₁ →
      (poly l₁ y₁ = poly l₂ y₂ ↔ l₁ = l₂ ∧ y₁ = y₂)
  | [], [], _, _, _, _, _, _, _ => by simp [poly]
  | a :: l₁, b :: l₂, hlen, y₁, y₂, hl₁, hl₂, hy₁, hy₂ => by
    have hlen' : l₁.length = l₂.length := by simpa using hlen
    have hr₁ : poly l₁ y₁ < Ω₁ ^ (l₁.length + 1 : O) :=
      poly_lt_opow (fun c hc => hl₁ c (by simp [hc])) hy₁
    have hr₂ : poly l₂ y₂ < Ω₁ ^ (l₁.length + 1 : O) := by
      rw [hlen']
      exact poly_lt_opow (fun c hc => hl₂ c (by simp [hc])) hy₂
    constructor
    · intro heq
      rw [poly_cons, poly_cons, hlen'] at heq
      have hab : a = b := by
        have h1 := congrArg (· / Ω₁ ^ (l₂.length + 1 : O)) heq
        rw [mul_add_div_eq (hlen' ▸ hr₁), mul_add_div_eq (hlen' ▸ hr₂)] at h1
        exact h1
      have hrs : poly l₁ y₁ = poly l₂ y₂ := by
        have h1 := congrArg (· % Ω₁ ^ (l₂.length + 1 : O)) heq
        rw [mul_add_mod_eq (hlen' ▸ hr₁), mul_add_mod_eq (hlen' ▸ hr₂)] at h1
        exact h1
      have hrec := (poly_eq_iff hlen' (fun c hc => hl₁ c (by simp [hc]))
        (fun c hc => hl₂ c (by simp [hc])) hy₁ hy₂).mp hrs
      exact ⟨by rw [hab, hrec.1], hrec.2⟩
    · rintro ⟨h1, rfl⟩
      rw [h1]

theorem poly_lt_of_lexLt : ∀ {l₁ l₂ : List O}, l₁.length = l₂.length → LexLt l₁ l₂ →
    ∀ {y₁ y₂ : O}, (∀ c ∈ l₁, c < Ω₁) → (∀ c ∈ l₂, c < Ω₁) → y₁ < Ω₁ → y₂ < Ω₁ →
      poly l₁ y₁ < poly l₂ y₂
  | [], _, _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, [], _, h, _, _, _, _, _, _ => h.elim
  | a :: l₁, b :: l₂, hlen, hlex, y₁, y₂, hl₁, hl₂, hy₁, hy₂ => by
    have hlen' : l₁.length = l₂.length := by simpa using hlen
    rw [poly_cons, poly_cons, hlen']
    rcases hlex with hab | ⟨rfl, hlex'⟩
    · have hr₁ : poly l₁ y₁ < Ω₁ ^ (l₂.length + 1 : O) := by
        rw [← hlen']; exact poly_lt_opow (fun c hc => hl₁ c (by simp [hc])) hy₁
      calc Ω₁ ^ (l₂.length + 1 : O) * a + poly l₁ y₁
          < Ω₁ ^ (l₂.length + 1 : O) * a + Ω₁ ^ (l₂.length + 1 : O) := add_lt_add_right hr₁ _
        _ = Ω₁ ^ (l₂.length + 1 : O) * (a + 1) := by rw [mul_add_one]
        _ ≤ Ω₁ ^ (l₂.length + 1 : O) * b :=
            mul_le_mul_right (Order.add_one_le_of_lt hab) _
        _ ≤ Ω₁ ^ (l₂.length + 1 : O) * b + poly l₂ y₂ := le_self_add
    · exact add_lt_add_right (poly_lt_of_lexLt hlen' hlex'
        (fun c hc => hl₁ c (by simp [hc])) (fun c hc => hl₂ c (by simp [hc])) hy₁ hy₂) _

theorem poly_lt_iff_lex {l₁ l₂ : List O} (hlen : l₁.length = l₂.length)
    {y₁ y₂ : O} (hl₁ : ∀ c ∈ l₁, c < Ω₁) (hl₂ : ∀ c ∈ l₂, c < Ω₁) (hy₁ : y₁ < Ω₁) (hy₂ : y₂ < Ω₁) :
    poly l₁ y₁ < poly l₂ y₂ ↔ LexLt l₁ l₂ ∨ (l₁ = l₂ ∧ y₁ < y₂) := by
  constructor
  · intro hlt
    rcases lex_trichotomy l₁ l₂ hlen with h | rfl | h
    · exact Or.inl h
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hge
      push Not at hge
      have : poly l₁ y₂ ≤ poly l₁ y₁ := by
        clear hlt hl₂ hlen
        induction l₁ with
        | nil => exact hge
        | cons a l ih =>
          rw [poly_cons, poly_cons]
          exact add_le_add_right (ih (fun c hc => hl₁ c (by simp [hc]))) _
      exact hlt.not_ge this
    · exact absurd (poly_lt_of_lexLt hlen.symm h hl₂ hl₁ hy₂ hy₁) hlt.asymm
  · rintro (h | ⟨rfl, hy⟩)
    · exact poly_lt_of_lexLt hlen h hl₁ hl₂ hy₁ hy₂
    · clear hl₂ hlen
      induction l₁ with
      | nil => exact hy
      | cons a l ih =>
        rw [poly_cons, poly_cons]
        exact add_lt_add_right (ih (fun c hc => hl₁ c (by simp [hc]))) _

theorem poly_add_exists {B : O} (hB_le : B ≤ Ω₁) (hB_prin : IsPrincipal (· + ·) B) :
    ∀ {l₁ l₂ : List O}, l₁.length = l₂.length →
    ∀ {y₁ y₂ : O}, (∀ c ∈ l₁, c < B) → (∀ c ∈ l₂, c < B) → y₁ < B → y₂ < B →
      ∃ l₃ y₃, l₃.length = l₁.length ∧ (∀ c ∈ l₃, c < B) ∧ y₃ < B ∧
        poly l₁ y₁ + poly l₂ y₂ = poly l₃ y₃
  | [], [], _, y₁, y₂, _, _, hy₁, hy₂ =>
    ⟨[], y₁ + y₂, rfl, fun _ h => absurd h List.not_mem_nil, hB_prin hy₁ hy₂, rfl⟩
  | a :: l₁, b :: l₂, hlen, y₁, y₂, hl₁, hl₂, hy₁, hy₂ => by
    have hlen' : l₁.length = l₂.length := by simpa using hlen
    rcases eq_or_ne b 0 with rfl | hb
    · obtain ⟨l₃, y₃, hl3len, hl3, hy3, hsum⟩ :=
        poly_add_exists hB_le hB_prin hlen'
          (fun c hc => hl₁ c (by simp [hc])) (fun c hc => hl₂ c (by simp [hc])) hy₁ hy₂
      refine ⟨a :: l₃, y₃, by simp [hl3len], ?_, hy3, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hl₁ c (by simp)
        · exact hl3 c hc
      · rw [poly_cons, poly_zero_cons, add_assoc, hsum, poly_cons, hl3len]
    · have hr₁ : poly l₁ y₁ < Ω₁ ^ (l₁.length + 1 : O) :=
        poly_lt_opow (fun c hc => (hl₁ c (by simp [hc])).trans_le hB_le) (hy₁.trans_le hB_le)
      have hprin : IsPrincipal (· + ·) (Ω₁ ^ (l₁.length + 1 : O)) := by
        simpa [Ordinal.opow_zero, mul_one] using Ω₁_opow_principal_add (l₁.length + 1 : O) 0
      have h1 : poly l₁ y₁ + Ω₁ ^ (l₁.length + 1 : O) = Ω₁ ^ (l₁.length + 1 : O) :=
        (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp hprin) (poly l₁ y₁) hr₁
      have hb1 : (1 : O) ≤ b := Order.one_le_iff_ne_zero.mpr hb
      have habsorb : poly l₁ y₁ + Ω₁ ^ (l₁.length + 1 : O) * b = Ω₁ ^ (l₁.length + 1 : O) * b := by
        have hdecomp : 1 + (b - 1) = b := Ordinal.add_sub_cancel_of_le hb1
        calc poly l₁ y₁ + Ω₁ ^ (l₁.length + 1 : O) * b
            = poly l₁ y₁ + Ω₁ ^ (l₁.length + 1 : O) * (1 + (b - 1)) := by rw [hdecomp]
          _ = poly l₁ y₁ + (Ω₁ ^ (l₁.length + 1 : O) + Ω₁ ^ (l₁.length + 1 : O) * (b - 1)) := by
                rw [mul_add, mul_one]
          _ = (poly l₁ y₁ + Ω₁ ^ (l₁.length + 1 : O)) + Ω₁ ^ (l₁.length + 1 : O) * (b - 1) := by
                rw [add_assoc]
          _ = Ω₁ ^ (l₁.length + 1 : O) + Ω₁ ^ (l₁.length + 1 : O) * (b - 1) := by rw [h1]
          _ = Ω₁ ^ (l₁.length + 1 : O) * (1 + (b - 1)) := by rw [mul_add, mul_one]
          _ = Ω₁ ^ (l₁.length + 1 : O) * b := by rw [hdecomp]
      refine ⟨(a + b) :: l₂, y₂, by simp [hlen'], ?_, hy₂, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hB_prin (hl₁ a (by simp)) (hl₂ b (by simp))
        · exact hl₂ c (by simp [hc])
      · rw [poly_cons, poly_cons, ← hlen']
        calc Ω₁ ^ (l₁.length + 1 : O) * a + poly l₁ y₁ +
              (Ω₁ ^ (l₁.length + 1 : O) * b + poly l₂ y₂)
            = Ω₁ ^ (l₁.length + 1 : O) * a + (poly l₁ y₁ + Ω₁ ^ (l₁.length + 1 : O) * b) +
              poly l₂ y₂ := by simp only [add_assoc]
          _ = Ω₁ ^ (l₁.length + 1 : O) * a + Ω₁ ^ (l₁.length + 1 : O) * b + poly l₂ y₂ := by
                rw [habsorb]
          _ = Ω₁ ^ (l₁.length + 1 : O) * (a + b) + poly l₂ y₂ := by rw [mul_add]
          _ = poly ((a + b) :: l₂) y₂ := by rw [poly_cons, ← hlen']

theorem poly_mod_Ω₁ : ∀ (l : List O) {y : O}, y < Ω₁ → poly l y % Ω₁ = y
  | [], y, hy => Ordinal.mod_eq_of_lt hy
  | a :: l, y, hy => by
    rw [poly_cons]
    have hpow : Ω₁ ^ (l.length + 1 : O) = Ω₁ * Ω₁ ^ (l.length : O) := by
      have : (l.length + 1 : O) = 1 + (l.length : O) := by
        exact_mod_cast Nat.add_comm l.length 1
      rw [this, Ordinal.opow_add, Ordinal.opow_one]
    rw [hpow, mul_assoc]
    have h1 : (Ω₁ * (Ω₁ ^ (l.length : O) * a) + poly l y) % Ω₁ = poly l y % Ω₁ := by
      have hdecomp : Ω₁ * (poly l y / Ω₁) + poly l y % Ω₁ = poly l y :=
        Ordinal.div_add_mod (poly l y) Ω₁
      conv_lhs => rw [← hdecomp]
      rw [← add_assoc, ← mul_add, mul_add_mod_eq (Ordinal.mod_lt (poly l y) Ω₁_pos.ne')]
    rw [h1, poly_mod_Ω₁ l hy]

/-- `PolyLt B x`: if `x < Ω₁^ω`, then `x` is a base-`Ω₁` polynomial with all coefficients `< B`. -/
def PolyLt (B x : O) : Prop :=
  x < Ω₁ ^ (ω : O) → ∃ (l : List O) (y : O), (∀ c ∈ l, c < B) ∧ y < B ∧ x = poly l y

theorem polyLt_of_hull {A B : O}
    (hB_pos : 0 < B) (hB_le : B ≤ Ω₁) (hB_prin : IsPrincipal (· + ·) B)
    (hB_opow : ∀ r < B, ω ^ r < B)
    (hB_self : ∀ ξ < A, PolyLt B ξ → theta stdΩ 2 0 ξ < B) :
    ∀ {x : O}, C stdΩ 2 0 A B x → PolyLt B x := by
  intro x hx
  induction hx with
  | lowΩ h =>
    simp [stdΩ] at h
    subst h
    intro _
    exact ⟨[], 0, fun _ hc => absurd hc List.not_mem_nil, hB_pos, rfl⟩
  | lowβ h =>
    intro _
    exact ⟨[], _, fun _ hc => absurd hc List.not_mem_nil, h, rfl⟩
  | @add x y _ _ ih1 ih2 =>
    intro hxy
    have hx_lt : x < Ω₁ ^ (ω : O) := (le_self_add (a := x) (b := y)).trans_lt hxy
    have hy_lt : y < Ω₁ ^ (ω : O) := (le_add_self (a := y) (b := x)).trans_lt hxy
    obtain ⟨l₁, y₁, hl₁, hy₁, rfl⟩ := ih1 hx_lt
    obtain ⟨l₂, y₂, hl₂, hy₂, rfl⟩ := ih2 hy_lt
    let m := max l₁.length l₂.length
    let l₁' := List.replicate (m - l₁.length) 0 ++ l₁
    let l₂' := List.replicate (m - l₂.length) 0 ++ l₂
    have hlen : l₁'.length = l₂'.length := by
      simp only [l₁', l₂', List.length_append, List.length_replicate]
      omega
    have hl₁' : ∀ c ∈ l₁', c < B := by
      intro c hc
      rcases List.mem_append.mp hc with h | h
      · rw [List.eq_of_mem_replicate h]; exact hB_pos
      · exact hl₁ c h
    have hl₂' : ∀ c ∈ l₂', c < B := by
      intro c hc
      rcases List.mem_append.mp hc with h | h
      · rw [List.eq_of_mem_replicate h]; exact hB_pos
      · exact hl₂ c h
    obtain ⟨l₃, y₃, _, hl₃, hy₃, hsum⟩ := poly_add_exists hB_le hB_prin hlen hl₁' hl₂' hy₁ hy₂
    exact ⟨l₃, y₃, hl₃, hy₃, by rw [← poly_pad (m - l₁.length) l₁ y₁,
      ← poly_pad (m - l₂.length) l₂ y₂, hsum]⟩
  | @high k ξ hm hk _ _ ih =>
    have hk1 : k = 1 := by omega
    subst hk1
    intro hlt
    have hξ_mw : ξ < Ω₁ * ω := (theta_std_two_one_lt_opow_omega_iff ξ).mp hlt
    have hξ_opow : ξ < Ω₁ ^ (ω : O) :=
      hξ_mw.trans (by
        have h2 : (2 : O) < ω := Ordinal.natCast_lt_omega0 2
        calc Ω₁ * ω < Ω₁ * Ω₁ := mul_lt_mul_of_pos_left omega0_lt_Ω₁ Ω₁_pos
          _ = Ω₁ ^ (2 : O) := by rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
          _ < Ω₁ ^ (ω : O) := (isNormal_opow one_lt_Ω₁).strictMono h2)
    obtain ⟨l, y, _, hy, rfl⟩ := ih hξ_opow
    have hy_Ω₁ : y < Ω₁ := hy.trans_le hB_le
    have hγ : poly l y / Ω₁ < ω := (Ordinal.lt_mul_iff_div_lt Ω₁_pos.ne').mp hξ_mw
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hγ
    have hmod : poly l y % Ω₁ = y := poly_mod_Ω₁ l hy_Ω₁
    have hsq : poly l y < Ω₁ * Ω₁ :=
      hξ_mw.trans (mul_lt_mul_of_pos_left omega0_lt_Ω₁ Ω₁_pos)
    rw [theta_std_two_one_formula _ hsq, hmod, hn]
    refine ⟨ω ^ y :: List.replicate n 0, 0, ?_, hB_pos, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hB_opow y hy
      · rw [List.eq_of_mem_replicate hc]; exact hB_pos
    · rw [poly_cons, List.length_replicate, poly_allzero (fun c hc => List.eq_of_mem_replicate hc),
        add_zero]
      congr 2
      exact_mod_cast Nat.add_comm 1 n
  | @self ξ hξ _ ih =>
    intro _
    exact ⟨[], theta stdΩ 2 0 ξ, fun _ hc => absurd hc List.not_mem_nil, hB_self ξ hξ ih, rfl⟩

/-- `C stdΩ 2 0 A B` is closed under right-multiplication by a natural number (finite repeated addition). -/
theorem mul_nat_mem_C {A B : O} (hB_pos : 0 < B) {x : O} (hx : C stdΩ 2 0 A B x) :
    ∀ n : ℕ, C stdΩ 2 0 A B (x * (n : O))
  | 0 => by rw [Nat.cast_zero, mul_zero]; exact Hull.lowβ hB_pos
  | n + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact Hull.add (mul_nat_mem_C hB_pos hx n) hx

theorem Ω₁_mem_C {A B : O} (hB_pos : 0 < B) : C stdΩ 2 0 A B Ω₁ := by
  have h0 : theta stdΩ 2 1 0 = Ω₁ := theta_zero (by omega) stdLadder
  rw [← h0]
  exact Hull.high (k := 1) (by omega) (by omega) (stdLadder.pos 3) (Hull.lowβ hB_pos)

theorem Ω₁_opow_mul_opow_omega_mem_C {A B : O} (hB_pos : 0 < B) (hB_le : B ≤ Ω₁)
    (n : ℕ) {r : O} (hr : r < B) :
    C stdΩ 2 0 A B (Ω₁ ^ ((n + 1 : ℕ) : O) * ω ^ r) := by
  have hn : (n : O) < Ω₁ := (Ordinal.natCast_lt_omega0 n).trans omega0_lt_Ω₁
  have hr_Ω₁ : r < Ω₁ := hr.trans_le hB_le
  have hθ := theta_std_two_one_mul_add hn hr_Ω₁
  have hcomm : (1 : O) + (n : O) = ((n + 1 : ℕ) : O) := by
    exact_mod_cast Nat.add_comm 1 n
  rw [hcomm] at hθ
  rw [← hθ]
  have harg_lt : Ω₁ * (n : O) + r < stdΩ 3 := by
    have h1 : Ω₁ * (n : O) + r < Ω₁ * Ω₁ := by
      calc Ω₁ * (n : O) + r < Ω₁ * (n : O) + Ω₁ := add_lt_add_right hr_Ω₁ _
        _ = Ω₁ * ((n : O) + 1) := by rw [mul_add_one]
        _ < Ω₁ * Ω₁ := mul_lt_mul_of_pos_left (stdLadder.add_one_lt hn) Ω₁_pos
    exact h1.trans ((mul_lt_Ω₂ Ω₁_lt_Ω₂ Ω₁_lt_Ω₂).trans (stdLadder.lt_succ 2))
  exact Hull.high (k := 1) (by omega) (by omega) harg_lt
    (Hull.add (mul_nat_mem_C hB_pos (Ω₁_mem_C hB_pos) n) (Hull.lowβ hr))

theorem Ω₁_opow_mul_mem_C {A B : O} (hB_pos : 0 < B) (hB_le : B ≤ Ω₁) (n : ℕ) :
    ∀ a : O, a < B → C stdΩ 2 0 A B (Ω₁ ^ ((n + 1 : ℕ) : O) * a) := by
  intro a
  refine Ordinal.lt_wf.induction
    (C := fun a => a < B → C stdΩ 2 0 A B (Ω₁ ^ ((n + 1 : ℕ) : O) * a)) a fun a ih ha => ?_
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [mul_zero]; exact Hull.lowβ hB_pos
  · let r := Ordinal.log ω a
    have hr_le : r ≤ a := Ordinal.log_le_self ω a
    have hr_lt : r < B := hr_le.trans_lt ha
    have hpow_pos : (0 : O) < ω ^ r := Ordinal.opow_pos r omega0_pos
    have hdiv_lt : a / ω ^ r < ω := by
      rw [← Ordinal.lt_mul_iff_div_lt hpow_pos.ne', ← Ordinal.opow_succ]
      exact Ordinal.lt_opow_succ_log_self one_lt_omega0 a
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiv_lt
    have hmod_lt_pow : a % ω ^ r < ω ^ r := Ordinal.mod_lt a hpow_pos.ne'
    have hmod_lt_a : a % ω ^ r < a := hmod_lt_pow.trans_le (Ordinal.opow_log_le_self ω ha0)
    have hdecomp : ω ^ r * (k : O) + a % ω ^ r = a := by
      rw [← hk]
      exact Ordinal.div_add_mod a (ω ^ r)
    rw [← hdecomp, mul_add, ← mul_assoc]
    exact Hull.add
      (mul_nat_mem_C hB_pos (Ω₁_opow_mul_opow_omega_mem_C hB_pos hB_le n hr_lt) k)
      (ih (a % ω ^ r) hmod_lt_a (hmod_lt_a.trans ha))

/-- Every base-`Ω₁` polynomial with coefficients `< B` (where `0 < B ≤ Ω₁`)
    lies in `C stdΩ 2 0 A B`. -/
theorem poly_mem_C {A B : O} (hB_pos : 0 < B) (hB_le : B ≤ Ω₁) :
    ∀ {l : List O} {y : O}, (∀ c ∈ l, c < B) → y < B → C stdΩ 2 0 A B (poly l y)
  | [], y, _, hy => Hull.lowβ hy
  | a :: l, y, hl, hy => by
    rw [poly_cons]
    have h1 : C stdΩ 2 0 A B (Ω₁ ^ (l.length + 1 : O) * a) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        Ω₁_opow_mul_mem_C hB_pos hB_le l.length a (hl a (by simp))
    exact Hull.add h1 (poly_mem_C hB_pos hB_le (fun c hc => hl c (by simp [hc])) hy)


/-! ### 4. Uniform finitary Veblen bounds and exact Small Veblen Ordinal collapse -/

theorem theta_std_two_zero_lt_Ω₁ {α : O} (hmem : C stdΩ 2 0 0 Ω₁ α) :
    theta stdΩ 2 0 α < Ω₁ := by
  obtain ⟨β₀, hβ₀, hmem₀⟩ := Hull.exists_lt_of_isSuccLimit_beta Ω₁_isSuccLimit hmem
  exact theta_lt_of_mem_zero (by omega) stdLadder ⟨β₀, hβ₀, hmem₀⟩

theorem poly_lt_Ω₁_implies_allzero :
    ∀ {l : List O} {y : O}, poly l y < Ω₁ → ∀ c ∈ l, c = 0
  | [], _, _, _, hc => absurd hc List.not_mem_nil
  | a :: l, y, hlt, c, hc => by
    have ha0 : a = 0 := by
      by_contra ha
      have ha1 : (1 : O) ≤ a := Order.one_le_iff_ne_zero.mpr ha
      have hge : Ω₁ ≤ poly (a :: l) y := by
        rw [poly_cons]
        have h1 : Ω₁ ≤ Ω₁ ^ (l.length + 1 : O) := by
          simpa [Ordinal.opow_one] using
            Ordinal.opow_le_opow_right Ω₁_pos (le_add_self (a := (1 : O)) (b := (l.length : O)))
        calc Ω₁ ≤ Ω₁ ^ (l.length + 1 : O) := h1
          _ = Ω₁ ^ (l.length + 1 : O) * 1 := (mul_one _).symm
          _ ≤ Ω₁ ^ (l.length + 1 : O) * a := mul_le_mul_right ha1 _
          _ ≤ Ω₁ ^ (l.length + 1 : O) * a + poly l y := le_self_add
      exact hlt.not_ge hge
    subst ha0
    rw [poly_zero_cons] at hlt
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · exact poly_lt_Ω₁_implies_allzero hlt c hc

theorem Ω₁_le_poly_of_exists_ne_zero {l : List O} {y : O} (h : ∃ c ∈ l, c ≠ 0) :
    Ω₁ ≤ poly l y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc, hne⟩ := h
  exact hne (poly_lt_Ω₁_implies_allzero hlt c hc)

theorem isSuccLimit_of_principal_of_one_lt {T : O} (hT : IsPrincipal (· + ·) T) (h1 : 1 < T) :
    Order.IsSuccLimit T :=
  ⟨fun hmin => (zero_lt_one.trans h1).not_ge (hmin (zero_le (a := T))),
    Order.isSuccPrelimit_iff_succ_lt.mpr fun x hx => by
      rw [Order.succ_eq_add_one]
      exact hT hx h1⟩

theorem principal_mul_omega_le {T a : O} (hT : IsPrincipal (· + ·) T) (ha : a < T) :
    a * ω ≤ T := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hnat : ∀ n : ℕ, a * (n : O) < T := by
      intro n
      induction n with
      | zero => simp [zero_le.trans_lt ha]
      | succ n ih =>
        rw [Nat.cast_succ, mul_add_one]
        exact hT ih ha
    rw [(Ordinal.isNormal_mul_right (pos_iff_ne_zero.mpr ha0)).apply_of_isSuccLimit
      Ordinal.isSuccLimit_omega0]
    refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hx
    exact (hnat n).le

theorem opow_le_theta_std_two_zero (x : O) (hx : x < Ω₁) :
    ω ^ x ≤ theta stdΩ 2 0 x := by
  refine Ordinal.lt_wf.induction
    (C := fun x => x < Ω₁ → ω ^ x ≤ theta stdΩ 2 0 x) x (fun x ih hx => ?_) hx
  have hθ_lt : theta stdΩ 2 0 x < Ω₁ := theta_std_two_zero_lt_Ω₁ (Hull.lowβ hx)
  have hθ_prin : IsPrincipal (· + ·) (theta stdΩ 2 0 x) :=
    theta_principal (by omega) stdLadder
  rcases Ordinal.zero_or_succ_or_isSuccLimit x with rfl | ⟨y, rfl⟩ | hlim
  · rw [Ordinal.opow_zero]
    simpa [stdΩ] using Omega_le_theta (by omega) stdLadder (α := 0)
  · rw [Order.succ_eq_add_one] at hx hθ_lt hθ_prin ih ⊢
    have hy_lt : y < y + 1 := Order.lt_succ y
    have hy_Ω₁ : y < Ω₁ := hy_lt.trans hx
    have hθ_gt : y + 1 < theta stdΩ 2 0 (y + 1) :=
      lt_theta (by omega) stdLadder hx
    have hst : theta stdΩ 2 0 y < theta stdΩ 2 0 (y + 1) :=
      theta_lt_theta (by omega) hy_lt hθ_lt (Hull.lowβ (hy_lt.trans hθ_gt))
        (theta_std_two_zero_lt_Ω₁ (Hull.lowβ hy_Ω₁))
    have hpy : ω ^ y < theta stdΩ 2 0 (y + 1) :=
      (ih y hy_lt hy_Ω₁).trans_lt hst
    rw [Ordinal.opow_add, Ordinal.opow_one]
    exact principal_mul_omega_le hθ_prin hpy
  · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
    refine Ordinal.iSup_le fun ⟨y, hy⟩ => ?_
    have hy_Ω₁ : y < Ω₁ := hy.trans hx
    have hθ_gt : x < theta stdΩ 2 0 x := lt_theta (by omega) stdLadder hx
    have hst : theta stdΩ 2 0 y < theta stdΩ 2 0 x :=
      theta_lt_theta (by omega) hy hθ_lt (Hull.lowβ (hy.trans hθ_gt))
        (theta_std_two_zero_lt_Ω₁ (Hull.lowβ hy_Ω₁))
    exact (ih y hy hy_Ω₁).trans hst.le

theorem theta_std_two_zero_le_opow_succ (x : O) (hx : x < Ω₁) :
    theta stdΩ 2 0 x ≤ ω ^ (x + 1) := by
  refine Ordinal.lt_wf.induction
    (C := fun x => x < Ω₁ → theta stdΩ 2 0 x ≤ ω ^ (x + 1)) x (fun x ih hx => ?_) hx
  have hB_lt : ω ^ (x + 1) < Ω₁ := opow_omega_lt_Ω₁ (stdLadder.add_one_lt hx)
  have hB_prin : IsPrincipal (· + ·) (ω ^ (x + 1)) :=
    isPrincipal_add_omega0_opow (x + 1)
  have hB_pos : (0 : O) < ω ^ (x + 1) := Ordinal.opow_pos (x + 1) omega0_pos
  have hx_lt_B : x < ω ^ (x + 1) :=
    (isNormal_opow one_lt_omega0).strictMono.le_apply.trans_lt
      ((isNormal_opow one_lt_omega0).strictMono (Order.lt_succ x))
  have hclosed : ∀ z, C stdΩ 2 0 x (ω ^ (x + 1)) z → z < Ω₁ → z < ω ^ (x + 1) := by
    intro z hz
    induction hz with
    | lowΩ h =>
      intro _
      simp [stdΩ] at h
      subst h
      exact hB_pos
    | lowβ h => intro _; exact h
    | @add a b _ _ ih1 ih2 =>
      intro hab
      exact hB_prin
        (ih1 ((le_self_add (a := a) (b := b)).trans_lt hab))
        (ih2 ((le_add_self (a := b) (b := a)).trans_lt hab))
    | @high k ξ hm hk _ _ _ =>
      intro hlt
      exfalso
      have hk1 : k = 1 := by omega
      subst hk1
      have hge : Ω₁ ≤ theta stdΩ 2 1 ξ := Omega_le_theta (by omega) stdLadder
      exact hlt.not_ge hge
    | @self ξ hξ _ _ =>
      intro _
      have hξ_Ω₁ : ξ < Ω₁ := hξ.trans hx
      have hle := ih ξ hξ hξ_Ω₁
      have hsucc : ξ + 1 ≤ x := Order.add_one_le_of_lt hξ
      exact hle.trans_lt
        ((isNormal_opow one_lt_omega0).strictMono (hsucc.trans_lt (Order.lt_succ x)))
  exact theta_le_of_candidate (by omega) ⟨hB_lt, hclosed, Hull.lowβ hx_lt_B⟩

/-- Iterated section `Secs f P k` for a prefix `P` with `k` further coordinates after `P`. -/
noncomputable def Secs (f : O → O) : List O → ℕ → (O → O)
  | [], _ => f
  | a :: P, k => Secs (Sec (P.length + k) f a) P k

theorem Secs_props {f : O → O} (hn : Order.IsNormal f) (hp : 0 < f 0) :
    ∀ (P : List O) (k : ℕ), Order.IsNormal (Secs f P k) ∧ 0 < Secs f P k 0
  | [], _ => ⟨hn, hp⟩
  | a :: P, k =>
    let sp := sec_props (P.length + k) hn hp a
    Secs_props sp.1 sp.2.1 P k

theorem V_append_eq_Secs (f : O → O) :
    ∀ (P Q : List O), V f (P ++ Q) = V (Secs f P Q.length) Q
  | [], Q => rfl
  | a :: P, Q => by
    rw [List.cons_append, V_cons, List.length_append, Secs, V_append_eq_Secs]

theorem V_eq_Secs_zero (f : O → O) (l : List O) : V f l = Secs f l 0 := by
  have h := V_append_eq_Secs f l []
  simpa [V_nil] using h

theorem Secs_append_singleton (f : O → O) :
    ∀ (P : List O) (a : O) (k : ℕ),
      Secs f (P ++ [a]) k = Sec k (Secs f P (k + 1)) a
  | [], a, k => by simp [Secs]
  | b :: P, a, k => by
    rw [List.cons_append, Secs, Secs]
    have hlen : (P ++ [a]).length + k = P.length + (k + 1) := by
      simp [List.length_append]; omega
    rw [hlen]
    exact Secs_append_singleton (Sec (P.length + (k + 1)) f b) P a k

theorem lexLt_append_of_lt :
    ∀ (P : List O) {a b : O} (Q₁ Q₂ : List O), b < a →
      LexLt (P ++ b :: Q₁) (P ++ a :: Q₂)
  | [], _, _, _, _, hba => Or.inl hba
  | _ :: P, _, _, _, _, hba => Or.inr ⟨rfl, lexLt_append_of_lt P _ _ hba⟩

/-- General range-membership criterion for `V (ω^·) l`: if `z` is a limit ordinal closed under
    `ω^·` and under all `V (ω^·) R y` with `R.length = l.length`, `LexLt R l`, and all entries `< z`,
    and every entry of `l` is `< z`, then `z ∈ Set.range (V (ω^·) l)`. -/
theorem mem_range_V_of_closed {l : List O} {z : O}
    (hz_lim : Order.IsSuccLimit z)
    (hz_opow : ∀ r < z, ω ^ r < z)
    (hl_lt : ∀ c ∈ l, c < z)
    (hclosed : ∀ (R : List O) (y : O), R.length = l.length → LexLt R l →
      (∀ c ∈ R, c < z) → y < z → V (ω ^ ·) R y < z) :
    z ∈ Set.range (V (ω ^ ·) l) := by
  have hω_norm : Order.IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
  have hω_pos : (0 : O) < ω ^ (0 : O) := Ordinal.opow_pos 0 omega0_pos
  have hz_pos : (0 : O) < z := hz_lim.bot_lt
  have hprefix : ∀ (P Q : List O), P ++ Q = l → z ∈ Set.range (Secs (ω ^ ·) P Q.length) := by
    intro P
    refine List.reverseRecOn P ?_ ?_
    · intro Q _
      change z ∈ Set.range (ω ^ ·)
      refine ⟨z, le_antisymm ?_ hω_norm.strictMono.le_apply⟩
      change ω ^ z ≤ z
      rw [hω_norm.apply_of_isSuccLimit hz_lim]
      exact Ordinal.iSup_le fun ⟨r, hr⟩ => (hz_opow r hr).le
    · intro P' a ih Q hPQ
      rw [Secs_append_singleton]
      set g := Secs (ω ^ ·) P' (Q.length + 1)
      have hg_props := Secs_props hω_norm hω_pos P' (Q.length + 1)
      have ha_lt : a < z := hl_lt a (by rw [← hPQ]; simp)
      have hP'_lt : ∀ c ∈ P', c < z := fun c hc => hl_lt c (by rw [← hPQ]; simp [hc])
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [sec_zero Q.length hg_props.1 hg_props.2]
        have hPQ' : P' ++ (0 :: Q) = l := by simpa [List.append_assoc] using hPQ
        simpa [g] using ih (0 :: Q) hPQ'
      · cases Q with
        | nil =>
          change z ∈ Set.range (veblenWith g a)
          rw [Ordinal.mem_range_veblenWith hg_props.1 ha0]
          intro b hb
          have hnorm_b : Order.IsNormal (veblenWith g b) :=
            Ordinal.isNormal_veblenWith hg_props.1 b
          refine le_antisymm ?_ hnorm_b.strictMono.le_apply
          rw [hnorm_b.apply_of_isSuccLimit hz_lim]
          refine Ordinal.iSup_le fun ⟨y, hy⟩ => ?_
          have heq : veblenWith g b y = V (ω ^ ·) (P' ++ [b]) y := by
            rw [V_eq_Secs_zero, Secs_append_singleton]; rfl
          rw [heq]
          have hlen : (P' ++ [b]).length = l.length := by
            rw [← hPQ]; simp
          have hlex : LexLt (P' ++ [b]) l := by
            rw [← hPQ, List.append_nil]
            exact lexLt_append_of_lt P' [] [] hb
          have hR_lt : ∀ c ∈ P' ++ [b], c < z := by
            intro c hc
            rcases List.mem_append.mp hc with hc | hc
            · exact hP'_lt c hc
            · simp only [List.mem_singleton] at hc; subst hc; exact hb.trans ha_lt
          exact (hclosed (P' ++ [b]) y hlen hlex hR_lt hy).le
        | cons q Q' =>
          change z ∈ Set.range (finiteVeblen (Q'.length + 1) g (leadingCoordinates (Q'.length + 1) a))
          rw [LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading Q'.length hg_props.1 hg_props.2 ha0]
          intro b hb
          have hsec_b := sec_props (Q'.length + 1) hg_props.1 hg_props.2 b
          have hdiag_norm : Order.IsNormal (fun w => Sec Q'.length (Sec (Q'.length + 1) g b) w 0) :=
            LogicUnity.CrossRepo.RnSmallVeblenOrdinal.sec_diag_normal Q'.length hsec_b.1 hsec_b.2.1
          have hstep_eq : ∀ w,
              finiteVeblen (Q'.length + 1) g (Fin.cons b (leadingCoordinates Q'.length w)) 0 =
              Sec Q'.length (Sec (Q'.length + 1) g b) w 0 := fun w =>
            congrFun (LogicUnity.Lanes.AstraA6.finiteVeblen_block Q'.length g b
              (leadingCoordinates Q'.length w)) 0
          rw [hstep_eq z]
          refine le_antisymm ?_ hdiag_norm.strictMono.le_apply
          rw [hdiag_norm.apply_of_isSuccLimit hz_lim]
          refine Ordinal.iSup_le fun ⟨w, hw⟩ => ?_
          let R := P' ++ b :: w :: List.replicate Q'.length 0
          have heq : Sec Q'.length (Sec (Q'.length + 1) g b) w 0 = V (ω ^ ·) R 0 := by
            have h1 : V (ω ^ ·) R 0 = V (Secs (ω ^ ·) (P' ++ [b]) (Q'.length + 1)) (w :: List.replicate Q'.length 0) 0 := by
              have hR : R = (P' ++ [b]) ++ (w :: List.replicate Q'.length 0) := by
                simp [R, List.append_assoc]
              have hlenR : (w :: List.replicate Q'.length 0).length = Q'.length + 1 := by simp
              rw [hR, V_append_eq_Secs, hlenR]
            rw [h1, Secs_append_singleton, V_cons, List.length_replicate]
            have hsp := sec_props Q'.length hsec_b.1 hsec_b.2.1 w
            dsimp only [g, List.length_cons] at hsp ⊢
            rw [V_zeros hsp.1 hsp.2.1]
          rw [heq]
          have hlen : R.length = l.length := by
            rw [← hPQ]; simp [R, List.length_append]
          have hlex : LexLt R l := by
            rw [← hPQ, List.append_assoc]
            exact lexLt_append_of_lt P' (w :: List.replicate Q'.length 0) (q :: Q') hb
          have hR_lt : ∀ c ∈ R, c < z := by
            intro c hc
            simp only [R, List.mem_append, List.mem_cons] at hc
            rcases hc with hc | rfl | rfl | hc
            · exact hP'_lt c hc
            · exact hb.trans ha_lt
            · exact hw
            · rw [List.eq_of_mem_replicate hc]; exact hz_pos
          exact (hclosed R 0 hlen hlex hR_lt hz_pos).le
  rw [V_eq_Secs_zero]
  exact hprefix l [] (List.append_nil l)

/-- **Uniform finitary Veblen lower bound on `ϑ²₀`:**
    `V (ω^·) l x ≤ theta stdΩ 2 0 (poly l x)` for all `l, x < Ω₁`. -/
theorem V_le_theta_poly :
    ∀ {l : List O} {x : O}, (∀ c ∈ l, c < Ω₁) → x < Ω₁ →
      V (ω ^ ·) l x ≤ theta stdΩ 2 0 (poly l x) := by
  have hmain : ∀ α : O, α < Ω₁ ^ (ω : O) →
      ∀ (l : List O) (x : O), (∀ c ∈ l, c < Ω₁) → x < Ω₁ → α = poly l x →
        V (ω ^ ·) l x ≤ theta stdΩ 2 0 α := by
    intro α
    refine Ordinal.lt_wf.induction
      (C := fun α => α < Ω₁ ^ (ω : O) →
        ∀ (l : List O) (x : O), (∀ c ∈ l, c < Ω₁) → x < Ω₁ → α = poly l x →
          V (ω ^ ·) l x ≤ theta stdΩ 2 0 α) α fun α ih hα_lt l x hl hx hα_eq => ?_
    have hω_norm : Order.IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
    have hω_pos : (0 : O) < ω ^ (0 : O) := Ordinal.opow_pos 0 omega0_pos
    by_cases hallz : ∀ c ∈ l, c = 0
    · rw [hα_eq, poly_allzero hallz, V_allzero hω_norm hω_pos hallz]
      exact opow_le_theta_std_two_zero x hx
    · push Not at hallz
      have hΩ₁_le : Ω₁ ≤ α := hα_eq ▸ Ω₁_le_poly_of_exists_ne_zero hallz
      set T := theta stdΩ 2 0 α
      have hT_lt : T < Ω₁ := theta_std_two_zero_lt_Ω₁ (hα_eq ▸ poly_mem_C Ω₁_pos le_rfl hl hx)
      have hT_prin : IsPrincipal (· + ·) T := theta_principal (by omega) stdLadder
      have hT_pos : (0 : O) < T :=
        zero_lt_one.trans_le (by simpa [stdΩ] using Omega_le_theta (by omega) stdLadder (α := α))
      have h1_lt_T : (1 : O) < T := by
        have h0_lt : (0 : O) < α := Ω₁_pos.trans_le hΩ₁_le
        have h0_eq : theta stdΩ 2 0 0 = 1 := theta_zero (by omega) stdLadder
        rw [← h0_eq]
        exact theta_lt_theta (by omega) h0_lt hT_lt (Hull.lowβ hT_pos)
          (theta_std_two_zero_lt_Ω₁ (Hull.lowβ Ω₁_pos))
      have hT_lim : Order.IsSuccLimit T := isSuccLimit_of_principal_of_one_lt hT_prin h1_lt_T
      have hT_opow : ∀ r < T, ω ^ r < T := by
        intro r hr
        have hr_Ω₁ : r < Ω₁ := hr.trans hT_lt
        have hr_α : r < α := hr_Ω₁.trans_le hΩ₁_le
        exact (opow_le_theta_std_two_zero r hr_Ω₁).trans_lt
          (theta_lt_theta (by omega) hr_α hT_lt (Hull.lowβ hr)
            (theta_std_two_zero_lt_Ω₁ (Hull.lowβ hr_Ω₁)))
      have hPoly_C : ∀ {u : O}, C stdΩ 2 0 α T u → PolyLt T u := by
        refine polyLt_of_hull hT_pos hT_lt.le hT_prin hT_opow ?_
        intro ξ hξ hPξ
        obtain ⟨l', y', hl', hy', rfl⟩ := hPξ (hξ.trans hα_lt)
        exact theta_lt_theta (by omega) hξ hT_lt
          (poly_mem_C hT_pos hT_lt.le hl' hy')
          (theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl
            (fun c hc => (hl' c hc).trans hT_lt) (hy'.trans hT_lt)))
      -- Since `α ∈ C stdΩ 2 0 α T`, all base-`Ω₁` coefficients of `α = poly l x` are `< T`.
      obtain ⟨l', y', hl', hy', hα_eq'⟩ := hPoly_C (self_mem (by omega) hT_lt) hα_lt
      have hcoeffs : (∀ c ∈ l, c < T) ∧ x < T := by
        let m := max l.length l'.length
        let l_pad := List.replicate (m - l.length) 0 ++ l
        let l'_pad := List.replicate (m - l'.length) 0 ++ l'
        have hlen : l_pad.length = l'_pad.length := by
          simp only [l_pad, l'_pad, List.length_append, List.length_replicate]; omega
        have hpeq : poly l_pad x = poly l'_pad y' := by
          rw [poly_pad, poly_pad, ← hα_eq, ← hα_eq']
        have hlp_Ω₁ : ∀ c ∈ l_pad, c < Ω₁ := by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · rw [List.eq_of_mem_replicate hc]; exact Ω₁_pos
          · exact hl c hc
        have hl'p_T : ∀ c ∈ l'_pad, c < T := by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · rw [List.eq_of_mem_replicate hc]; exact hT_pos
          · exact hl' c hc
        obtain ⟨heq_l, heq_y⟩ := (poly_eq_iff hlen hlp_Ω₁
          (fun c hc => (hl'p_T c hc).trans hT_lt) hx (hy'.trans hT_lt)).mp hpeq
        refine ⟨fun c hc => ?_, heq_y ▸ hy'⟩
        have hc' : c ∈ l'_pad := heq_l ▸ List.mem_append_right _ hc
        exact hl'p_T c hc'
      have hT_range : T ∈ Set.range (V (ω ^ ·) l) := by
        refine mem_range_V_of_closed hT_lim hT_opow hcoeffs.1 ?_
        intro R y hRlen hRlex hR_lt hy_lt
        have hR_Ω₁ : ∀ c ∈ R, c < Ω₁ := fun c hc => (hR_lt c hc).trans hT_lt
        have hy_Ω₁ : y < Ω₁ := hy_lt.trans hT_lt
        have hlt_α : poly R y < α := by
          rw [hα_eq]
          exact poly_lt_of_lexLt hRlen hRlex hR_Ω₁ hl hy_Ω₁ hx
        have hle_θ : V (ω ^ ·) R y ≤ theta stdΩ 2 0 (poly R y) :=
          ih (poly R y) hlt_α (hlt_α.trans hα_lt) R y hR_Ω₁ hy_Ω₁ rfl
        have hθ_lt_T : theta stdΩ 2 0 (poly R y) < T :=
          theta_lt_theta (by omega) hlt_α hT_lt
            (poly_mem_C hT_pos hT_lt.le hR_lt hy_lt)
            (theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl hR_Ω₁ hy_Ω₁))
        exact hle_θ.trans_lt hθ_lt_T
      obtain ⟨y, hy_eq⟩ := hT_range
      have hxy : x ≤ y := by
        by_contra hlt_yx
        push Not at hlt_yx
        have hy_T : y < T := hlt_yx.trans hcoeffs.2
        have hlt_α : poly l y < α := by
          rw [hα_eq]
          exact (poly_lt_iff_lex rfl hl hl (hy_T.trans hT_lt) hx).mpr (Or.inr ⟨rfl, hlt_yx⟩)
        have hle_θ : V (ω ^ ·) l y ≤ theta stdΩ 2 0 (poly l y) :=
          ih (poly l y) hlt_α (hlt_α.trans hα_lt) l y hl (hy_T.trans hT_lt) rfl
        have hθ_lt_T : theta stdΩ 2 0 (poly l y) < T :=
          theta_lt_theta (by omega) hlt_α hT_lt
            (poly_mem_C hT_pos hT_lt.le hcoeffs.1 hy_T)
            (theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl hl (hy_T.trans hT_lt)))
        rw [hy_eq] at hle_θ
        exact (hle_θ.trans_lt hθ_lt_T).false
      calc V (ω ^ ·) l x ≤ V (ω ^ ·) l y := (V_normal hω_norm hω_pos l).monotone hxy
        _ = T := hy_eq
  intro l x hl hx
  exact hmain (poly l x) (poly_lt_opow_omega hl hx) l x hl hx rfl

theorem V_lt_of_lexLt {f : O → O} (hn : Order.IsNormal f) (hp : 0 < f 0) :
    ∀ {l₁ l₂ : List O}, l₁.length = l₂.length → LexLt l₁ l₂ →
    ∀ {y₁ y₂ : O}, (∀ c ∈ l₁, c < V f l₂ y₂) → y₁ < V f l₂ y₂ →
      V f l₁ y₁ < V f l₂ y₂
  | [], _, _, h, _, _, _, _ => h.elim
  | _ :: _, [], _, h, _, _, _, _ => h.elim
  | a :: P, b :: Q, hlen, hlex, y₁, y₂, hl₁, hy₁ => by
    have hlen' : P.length = Q.length := by simpa using hlen
    rcases hlex with hab | ⟨rfl, hlex'⟩
    · exact (FiniteArityVeblen.lt_of_lexLt hn hp hab hlen' y₁ y₂).mpr
        ⟨fun c hc => hl₁ c (by simp [hc]), hy₁⟩
    · rw [V_cons, V_cons, hlen']
      have sp := sec_props Q.length hn hp a
      exact V_lt_of_lexLt sp.1 sp.2.1 hlen' hlex'
        (fun c hc => by rw [← V_cons]; exact hl₁ c (by simp [hc]))
        (by rw [← V_cons]; exact hy₁)

theorem base_fixes_of_exists_ne_zero {f : O → O} (hn : Order.IsNormal f) (hp : 0 < f 0) :
    ∀ {l : List O}, (∃ c ∈ l, c ≠ 0) → ∀ x, f (V f l x) = V f l x
  | [], h, _ => by simp at h
  | a :: l, h, x => by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [V_cons, sec_zero l.length hn hp]
      have h' : ∃ c ∈ l, c ≠ 0 := by
        obtain ⟨c, hc, hne⟩ := h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact absurd rfl hne
        · exact ⟨c, hc, hne⟩
      exact base_fixes_of_exists_ne_zero hn hp h' x
    · exact base_fixes hn hp (pos_iff_ne_zero.mpr ha) l x

/-- **Uniform finitary Veblen upper bound on `ϑ²₀`:**
    `theta stdΩ 2 0 (poly l x) ≤ V (ω^·) l (x + 1)` whenever `l, x < Ω₁` and `V (ω^·) l (x + 1) < Ω₁`. -/
theorem theta_poly_le_V_succ :
    ∀ {l : List O} {x : O}, (∀ c ∈ l, c < Ω₁) → x < Ω₁ →
      V (ω ^ ·) l (x + 1) < Ω₁ →
      theta stdΩ 2 0 (poly l x) ≤ V (ω ^ ·) l (x + 1) := by
  have hmain : ∀ α : O, α < Ω₁ ^ (ω : O) →
      ∀ (l : List O) (x : O), (∀ c ∈ l, c < Ω₁) → x < Ω₁ →
        V (ω ^ ·) l (x + 1) < Ω₁ → α = poly l x →
        theta stdΩ 2 0 α ≤ V (ω ^ ·) l (x + 1) := by
    intro α
    refine Ordinal.lt_wf.induction
      (C := fun α => α < Ω₁ ^ (ω : O) →
        ∀ (l : List O) (x : O), (∀ c ∈ l, c < Ω₁) → x < Ω₁ →
          V (ω ^ ·) l (x + 1) < Ω₁ → α = poly l x →
          theta stdΩ 2 0 α ≤ V (ω ^ ·) l (x + 1)) α fun α ih hα_lt l x hl hx hB_lt hα_eq => ?_
    have hω_norm : Order.IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
    have hω_pos : (0 : O) < ω ^ (0 : O) := Ordinal.opow_pos 0 omega0_pos
    by_cases hallz : ∀ c ∈ l, c = 0
    · rw [hα_eq, poly_allzero hallz, V_allzero hω_norm hω_pos hallz]
      exact theta_std_two_zero_le_opow_succ x hx
    · push Not at hallz
      set B := V (ω ^ ·) l (x + 1)
      have hB_pos : (0 : O) < B := V_pos hω_norm hω_pos l (x + 1)
      have hB_fix : ω ^ B = B := base_fixes_of_exists_ne_zero hω_norm hω_pos hallz (x + 1)
      have hB_prin : IsPrincipal (· + ·) B := hB_fix ▸ isPrincipal_add_omega0_opow B
      have h1_lt_B : (1 : O) < B := by
        have : (1 : O) = ω ^ (0 : O) := (Ordinal.opow_zero ω).symm
        rw [this, ← hB_fix]
        exact hω_norm.strictMono hB_pos
      have hB_opow : ∀ r < B, ω ^ r < B := fun r hr => by
        rw [← hB_fix]; exact hω_norm.strictMono hr
      have hl_lt_B : ∀ c ∈ l, c < B := fun c hc =>
        (coord_le hω_norm hω_pos 0 hc).trans_lt
          ((V_normal hω_norm hω_pos l).strictMono ((zero_le (a := x)).trans_lt (Order.lt_succ x)))
      have hx_lt_B : x < B :=
        (Order.lt_succ x).trans_le (arg_le hω_norm hω_pos l (x + 1))
      have hPoly_C : ∀ {u : O}, C stdΩ 2 0 α B u → PolyLt B u := by
        refine polyLt_of_hull hB_pos hB_lt.le hB_prin hB_opow ?_
        intro ξ hξ hPξ
        obtain ⟨l', y', hl', hy', rfl⟩ := hPξ (hξ.trans hα_lt)
        let m := max l'.length l.length
        let l'_pad := List.replicate (m - l'.length) 0 ++ l'
        let l_pad := List.replicate (m - l.length) 0 ++ l
        have hlen : l'_pad.length = l_pad.length := by
          simp only [l'_pad, l_pad, List.length_append, List.length_replicate]; omega
        have hl'_pad_B : ∀ c ∈ l'_pad, c < B := by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · rw [List.eq_of_mem_replicate hc]; exact hB_pos
          · exact hl' c hc
        have hl_pad_Ω₁ : ∀ c ∈ l_pad, c < Ω₁ := by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · rw [List.eq_of_mem_replicate hc]; exact Ω₁_pos
          · exact hl c hc
        have hlt_pad : poly l'_pad y' < poly l_pad x := by
          rw [poly_pad, poly_pad, ← hα_eq]; exact hξ
        have hy'1_lt_B : y' + 1 < B := hB_prin hy' h1_lt_B
        have hV_lt_B : V (ω ^ ·) l'_pad (y' + 1) < B := by
          have hB_eq : B = V (ω ^ ·) l_pad (x + 1) := by
            simp only [B, l_pad, V_pad hω_norm hω_pos]
          rw [hB_eq]
          rcases (poly_lt_iff_lex hlen (fun c hc => (hl'_pad_B c hc).trans hB_lt)
              hl_pad_Ω₁ (hy'.trans hB_lt) hx).mp hlt_pad with hlex | ⟨heq_l, hy'_lt_x⟩
          · exact V_lt_of_lexLt hω_norm hω_pos hlen hlex
              (fun c hc => hB_eq ▸ hl'_pad_B c hc) (hB_eq ▸ hy'1_lt_B)
          · rw [heq_l]
            exact (V_normal hω_norm hω_pos l_pad).strictMono
              ((Order.add_one_le_of_lt hy'_lt_x).trans_lt (Order.lt_succ x))
        have hθ_le : theta stdΩ 2 0 (poly l' y') ≤ V (ω ^ ·) l'_pad (y' + 1) :=
          ih (poly l' y') hξ (hξ.trans hα_lt) l'_pad y'
            (fun c hc => (hl'_pad_B c hc).trans hB_lt) (hy'.trans hB_lt)
            (hV_lt_B.trans hB_lt) (poly_pad _ _ _).symm
        exact hθ_le.trans_lt hV_lt_B
      have hclosed : ∀ z, C stdΩ 2 0 α B z → z < Ω₁ → z < B := by
        intro z hz hz_Ω₁
        have hz_opow : z < Ω₁ ^ (ω : O) :=
          hz_Ω₁.trans ((isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0 |> fun h => by
            simpa [Ordinal.opow_one] using h)
        obtain ⟨l', y', _, hy', rfl⟩ := hPoly_C hz hz_opow
        rw [poly_allzero (poly_lt_Ω₁_implies_allzero hz_Ω₁)]
        exact hy'
      exact theta_le_of_candidate (by omega)
        ⟨hB_lt, hclosed, hα_eq ▸ poly_mem_C hB_pos hB_lt.le hl_lt_B hx_lt_B⟩
  intro l x hl hx hB_lt
  exact hmain (poly l x) (poly_lt_opow_omega hl hx) l x hl hx hB_lt rfl

/-- Exact polynomial representation of `Ω₁^(d+1)`. -/
theorem opow_nat_succ_eq_poly (d : ℕ) :
    Ω₁ ^ ((d + 1 : ℕ) : O) = poly (1 :: List.replicate d 0) 0 := by
  rw [poly_cons, List.length_replicate,
    poly_allzero (fun c hc => List.eq_of_mem_replicate hc), mul_one, add_zero]
  push_cast; rfl

/-- **Exact finite-arity Veblen collapse:** `theta stdΩ 2 0 (Ω₁^(d+1)) = svoStep d` for all `d : ℕ`. -/
theorem theta_std_two_zero_opow_nat (d : ℕ) :
    theta stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) = svoStep d := by
  have hω_norm : Order.IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
  have hω_pos : (0 : O) < ω ^ (0 : O) := Ordinal.opow_pos 0 omega0_pos
  let l₀ : List O := 1 :: List.replicate d 0
  have hl₀_Ω₁ : ∀ c ∈ l₀, c < Ω₁ := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact one_lt_Ω₁
    · rw [List.eq_of_mem_replicate hc]; exact Ω₁_pos
  have hpoly : Ω₁ ^ ((d + 1 : ℕ) : O) = poly l₀ 0 := opow_nat_succ_eq_poly d
  have hlower : svoStep d ≤ theta stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) := by
    rw [hpoly]
    exact V_le_theta_poly hl₀_Ω₁ Ω₁_pos
  have hA_lt : Ω₁ ^ ((d + 1 : ℕ) : O) < Ω₁ ^ (ω : O) :=
    (isNormal_opow one_lt_Ω₁).strictMono (by exact_mod_cast Ordinal.natCast_lt_omega0 (d + 1))
  have hB_lt : svoStep d < Ω₁ :=
    hlower.trans_lt (theta_std_two_zero_lt_Ω₁ (hpoly ▸ poly_mem_C Ω₁_pos le_rfl hl₀_Ω₁ Ω₁_pos))
  have h1_lt_B : (1 : O) < svoStep d := one_lt_svoStep d
  have hB_pos : (0 : O) < svoStep d := zero_lt_one.trans h1_lt_B
  have hB_fix : ω ^ svoStep d = svoStep d :=
    base_fixes hω_norm hω_pos zero_lt_one (List.replicate d 0) 0
  have hB_prin : IsPrincipal (· + ·) (svoStep d) := hB_fix ▸ isPrincipal_add_omega0_opow (svoStep d)
  have hB_opow : ∀ r < svoStep d, ω ^ r < svoStep d := fun r hr => by
    rw [← hB_fix]; exact hω_norm.strictMono hr
  have hl₀_B : ∀ c ∈ l₀, c < svoStep d := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1_lt_B
    · rw [List.eq_of_mem_replicate hc]; exact hB_pos
  have hPoly_C : ∀ {u : O}, C stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) (svoStep d) u → PolyLt (svoStep d) u := by
    refine polyLt_of_hull hB_pos hB_lt.le hB_prin hB_opow ?_
    intro ξ hξ hPξ
    obtain ⟨l', y', hl', hy', rfl⟩ := hPξ (hξ.trans hA_lt)
    let m := max l'.length l₀.length
    let l'_pad := List.replicate (m - l'.length) 0 ++ l'
    let l₀_pad := List.replicate (m - l₀.length) 0 ++ l₀
    have hlen : l'_pad.length = l₀_pad.length := by
      simp only [l'_pad, l₀_pad, List.length_append, List.length_replicate]; omega
    have hl'_pad_B : ∀ c ∈ l'_pad, c < svoStep d := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [List.eq_of_mem_replicate hc]; exact hB_pos
      · exact hl' c hc
    have hl₀_pad_Ω₁ : ∀ c ∈ l₀_pad, c < Ω₁ := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [List.eq_of_mem_replicate hc]; exact Ω₁_pos
      · exact hl₀_Ω₁ c hc
    have hlt_pad : poly l'_pad y' < poly l₀_pad 0 := by
      rw [poly_pad, poly_pad, ← hpoly]; exact hξ
    have hlex : LexLt l'_pad l₀_pad := by
      rcases (poly_lt_iff_lex hlen (fun c hc => (hl'_pad_B c hc).trans hB_lt)
          hl₀_pad_Ω₁ (hy'.trans hB_lt) Ω₁_pos).mp hlt_pad with h | ⟨_, h0⟩
      · exact h
      · exact (not_lt_bot h0).elim
    have hy'1_B : y' + 1 < svoStep d := hB_prin hy' h1_lt_B
    have hB_eq : svoStep d = V (ω ^ ·) l₀_pad 0 := by
      simp only [svoStep, l₀_pad, l₀, V_pad hω_norm hω_pos]
    have hV_lt_B : V (ω ^ ·) l'_pad (y' + 1) < svoStep d := by
      rw [hB_eq]
      exact V_lt_of_lexLt hω_norm hω_pos hlen hlex
        (fun c hc => hB_eq ▸ hl'_pad_B c hc) (hB_eq ▸ hy'1_B)
    have hθ_le : theta stdΩ 2 0 (poly l'_pad y') ≤ V (ω ^ ·) l'_pad (y' + 1) :=
      theta_poly_le_V_succ (fun c hc => (hl'_pad_B c hc).trans hB_lt) (hy'.trans hB_lt)
        (hV_lt_B.trans hB_lt)
    rw [poly_pad] at hθ_le
    exact hθ_le.trans_lt hV_lt_B
  have hclosed : ∀ z, C stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) (svoStep d) z → z < Ω₁ → z < svoStep d := by
    intro z hz hz_Ω₁
    have hz_opow : z < Ω₁ ^ (ω : O) :=
      hz_Ω₁.trans (by simpa [Ordinal.opow_one] using (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l', y', _, hy', rfl⟩ := hPoly_C hz hz_opow
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero hz_Ω₁)]
    exact hy'
  have hupper : theta stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) ≤ svoStep d :=
    theta_le_of_candidate (by omega)
      ⟨hB_lt, hclosed, hpoly ▸ poly_mem_C hB_pos hB_lt.le hl₀_B hB_pos⟩
  exact le_antisymm hupper hlower

theorem svo_lt_Ω₁ : smallVeblenOrdinal < Ω₁ := by
  rw [svo_eq_iSup]
  refine stdLadder.iSup_nat_lt fun d => ?_
  rw [← theta_std_two_zero_opow_nat d]
  have hl₀_Ω₁ : ∀ c ∈ (1 :: List.replicate d 0 : List O), c < Ω₁ := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact one_lt_Ω₁
    · rw [List.eq_of_mem_replicate hc]; exact Ω₁_pos
  exact theta_std_two_zero_lt_Ω₁ (opow_nat_succ_eq_poly d ▸ poly_mem_C Ω₁_pos le_rfl hl₀_Ω₁ Ω₁_pos)

theorem Ω₁_opow_omega_mem_C {A B : O} (h1 : 1 < B) :
    C stdΩ 2 0 A B (Ω₁ ^ (ω : O)) := by
  have h1_lt_Ω₂ : (1 : O) < stdΩ 3 := one_lt_Ω₁.trans (Ω₁_lt_Ω₂.trans (stdLadder.lt_succ 2))
  have hmw : theta stdΩ 2 1 1 = Ω₁ * ω := theta_one (by omega) stdLadder
  have hmw_lt : Ω₁ * ω < stdΩ 3 :=
    (mul_lt_Ω₂ Ω₁_lt_Ω₂ (omega0_lt_Ω₁.trans Ω₁_lt_Ω₂)).trans (stdLadder.lt_succ 2)
  rw [← theta_std_two_one_mul_omega]
  refine Hull.high (k := 1) (by omega) (by omega) hmw_lt ?_
  rw [← hmw]
  exact Hull.high (k := 1) (by omega) (by omega) h1_lt_Ω₂ (Hull.lowβ h1)

/-- **Exact Small Veblen Ordinal collapse:** `theta stdΩ 2 0 (Ω₁^ω) = smallVeblenOrdinal`. -/
theorem theta_std_two_zero_opow_omega :
    theta stdΩ 2 0 (Ω₁ ^ (ω : O)) = smallVeblenOrdinal := by
  have hω_norm : Order.IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
  have hω_pos : (0 : O) < ω ^ (0 : O) := Ordinal.opow_pos 0 omega0_pos
  have hB_lt : smallVeblenOrdinal < Ω₁ := svo_lt_Ω₁
  have h1_lt_B : (1 : O) < smallVeblenOrdinal :=
    (one_lt_svoStep 0).trans_le (by
      rw [svo_eq_iSup]
      exact Ordinal.le_iSup (fun d => svoStep d) 0)
  have hB_pos : (0 : O) < smallVeblenOrdinal := zero_lt_one.trans h1_lt_B
  have hB_prin : IsPrincipal (· + ·) smallVeblenOrdinal := by
    intro a b ha hb
    rw [svo_eq_iSup] at ha hb ⊢
    obtain ⟨d₁, hd₁⟩ := Ordinal.lt_iSup_iff.mp ha
    obtain ⟨d₂, hd₂⟩ := Ordinal.lt_iSup_iff.mp hb
    let d := max d₁ d₂
    have ha' : a < svoStep d := hd₁.trans_le (FiniteArityVeblen.svoStep_mono (le_max_left _ _))
    have hb' : b < svoStep d := hd₂.trans_le (FiniteArityVeblen.svoStep_mono (le_max_right _ _))
    have hfix : ω ^ svoStep d = svoStep d :=
      base_fixes hω_norm hω_pos zero_lt_one (List.replicate d 0) 0
    have hprin_d : IsPrincipal (· + ·) (svoStep d) := hfix ▸ isPrincipal_add_omega0_opow (svoStep d)
    exact (hprin_d ha' hb').trans_le (Ordinal.le_iSup (fun n => svoStep n) d)
  have hB_opow : ∀ r < smallVeblenOrdinal, ω ^ r < smallVeblenOrdinal := by
    intro r hr
    rw [svo_eq_iSup] at hr ⊢
    obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.mp hr
    have hfix : ω ^ svoStep d = svoStep d :=
      base_fixes hω_norm hω_pos zero_lt_one (List.replicate d 0) 0
    exact (hfix ▸ hω_norm.strictMono hd).trans_le (Ordinal.le_iSup (fun n => svoStep n) d)
  have hPoly_C : ∀ {u : O}, C stdΩ 2 0 (Ω₁ ^ (ω : O)) smallVeblenOrdinal u →
      PolyLt smallVeblenOrdinal u := by
    refine polyLt_of_hull hB_pos hB_lt.le hB_prin hB_opow ?_
    intro ξ hξ hPξ
    obtain ⟨l, y, hl, hy, rfl⟩ := hPξ hξ
    have hy1 : y + 1 < smallVeblenOrdinal := hB_prin hy h1_lt_B
    have hV_lt : V (ω ^ ·) l (y + 1) < smallVeblenOrdinal := V_lt_svo l (y + 1) hl hy1
    exact (theta_poly_le_V_succ (fun c hc => (hl c hc).trans hB_lt) (hy.trans hB_lt)
      (hV_lt.trans hB_lt)).trans_lt hV_lt
  have hclosed : ∀ z, C stdΩ 2 0 (Ω₁ ^ (ω : O)) smallVeblenOrdinal z →
      z < Ω₁ → z < smallVeblenOrdinal := by
    intro z hz hz_Ω₁
    have hz_opow : z < Ω₁ ^ (ω : O) :=
      hz_Ω₁.trans (by simpa [Ordinal.opow_one] using (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l', y', _, hy', rfl⟩ := hPoly_C hz hz_opow
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero hz_Ω₁)]
    exact hy'
  have hupper : theta stdΩ 2 0 (Ω₁ ^ (ω : O)) ≤ smallVeblenOrdinal :=
    theta_le_of_candidate (by omega) ⟨hB_lt, hclosed, Ω₁_opow_omega_mem_C h1_lt_B⟩
  have hlower : smallVeblenOrdinal ≤ theta stdΩ 2 0 (Ω₁ ^ (ω : O)) := by
    have hθ_lt : theta stdΩ 2 0 (Ω₁ ^ (ω : O)) < Ω₁ := hupper.trans_lt hB_lt
    have hθ_pos : (0 : O) < theta stdΩ 2 0 (Ω₁ ^ (ω : O)) :=
      zero_lt_one.trans_le (by simpa [stdΩ] using Omega_le_theta (by omega) stdLadder (α := Ω₁ ^ (ω : O)))
    have h1_lt_θ : (1 : O) < theta stdΩ 2 0 (Ω₁ ^ (ω : O)) := by
      have h0_eq : theta stdΩ 2 0 0 = 1 := theta_zero (by omega) stdLadder
      rw [← h0_eq]
      exact theta_lt_theta (by omega) (Ω₁_opow_pos ω) hθ_lt (Hull.lowβ hθ_pos)
        (theta_std_two_zero_lt_Ω₁ (Hull.lowβ Ω₁_pos))
    rw [svo_eq_iSup]
    refine Ordinal.iSup_le fun d => ?_
    rw [← theta_std_two_zero_opow_nat d]
    have hd_lt : Ω₁ ^ ((d + 1 : ℕ) : O) < Ω₁ ^ (ω : O) :=
      (isNormal_opow one_lt_Ω₁).strictMono (by exact_mod_cast Ordinal.natCast_lt_omega0 (d + 1))
    have hl₀_θ : ∀ c ∈ (1 :: List.replicate d 0 : List O), c < theta stdΩ 2 0 (Ω₁ ^ (ω : O)) := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h1_lt_θ
      · rw [List.eq_of_mem_replicate hc]; exact hθ_pos
    have hmem_d : C stdΩ 2 0 (Ω₁ ^ (ω : O)) (theta stdΩ 2 0 (Ω₁ ^ (ω : O))) (Ω₁ ^ ((d + 1 : ℕ) : O)) :=
      opow_nat_succ_eq_poly d ▸ poly_mem_C hθ_pos hθ_lt.le hl₀_θ hθ_pos
    have hθd_lt : theta stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) < Ω₁ := by
      rw [theta_std_two_zero_opow_nat d]
      exact (Ordinal.le_iSup (fun n => svoStep n) d).trans_lt (svo_eq_iSup ▸ hB_lt)
    exact (theta_lt_theta (by omega) hd_lt hθ_lt hmem_d hθd_lt).le
  exact le_antisymm hupper hlower


/-! ### 5. `HEIGHT` bridge and strict placement below `Θ²₀(3)`, `θ²₀`, and `oneInf stdΩ` -/

/-- `theta stdΩ 2 0 (Ω₁^(d+1)) = svoStep d < canonicalAnswer 2` for every `d : ℕ`. -/
theorem theta_std_two_zero_opow_nat_lt_canonicalAnswer (d : ℕ) :
    theta stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) <
      Proofs.N61.canonicalAnswer 2 := by
  rw [theta_std_two_zero_opow_nat d]
  exact LogicUnity.CrossRepo.RnSmallVeblenOrdinal.svoStep_lt_canonicalAnswer d

/-- **Unconditional `HEIGHT` lower bound at the Small Veblen Ordinal:**
    `theta stdΩ 2 0 (Ω₁^ω) = smallVeblenOrdinal ≤ canonicalAnswer 2`. -/
theorem theta_std_two_zero_opow_omega_le_canonicalAnswer :
    theta stdΩ 2 0 (Ω₁ ^ (ω : O)) ≤
      Proofs.N61.canonicalAnswer 2 := by
  rw [theta_std_two_zero_opow_omega]
  exact LogicUnity.CrossRepo.RnSmallVeblenOrdinal.smallVeblenOrdinal_le_canonicalAnswer

/-- **Unconditional `HEIGHT` lower bound on `coreBound`:**
    `theta stdΩ 2 0 (Ω₁^ω) = smallVeblenOrdinal ≤ coreBound`. -/
theorem theta_std_two_zero_opow_omega_le_coreBound :
    theta stdΩ 2 0 (Ω₁ ^ (ω : O)) ≤ Alexander313.Carlson.coreBound := by
  rw [theta_std_two_zero_opow_omega]
  exact LogicUnity.CrossRepo.RnSmallVeblenOrdinal.smallVeblenOrdinal_le_unmarkedOrderType.trans
    LogicUnity.CrossRepo.RnUnmarkedCore313.unmarkedOrderType_le_coreBound

/-- `bigTheta stdΩ 2 3 0 = theta stdΩ 2 0 (Ω₁^Ω₁)`. -/
theorem bigTheta_std_two_three_zero_eq :
    bigTheta stdΩ 2 3 0 = theta stdΩ 2 0 (Ω₁ ^ Ω₁) := by
  rw [bigTheta_of_lt (by omega), bigTheta_std_two_three_one]

/-- **Strict placement below `Θ²₀(3)`:**
    `smallVeblenOrdinal = theta stdΩ 2 0 (Ω₁^ω) < bigTheta stdΩ 2 3 0`. -/
theorem svo_lt_bigTheta_std_two_three_zero :
    smallVeblenOrdinal < bigTheta stdΩ 2 3 0 := by
  rw [← theta_std_two_zero_opow_omega, bigTheta_std_two_three_zero_eq]
  have hlt_arg : Ω₁ ^ (ω : O) < Ω₁ ^ Ω₁ :=
    (isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁
  have h3_lt : theta stdΩ 2 0 (Ω₁ ^ Ω₁) < Ω₁ := by
    rw [← bigTheta_std_two_three_zero_eq]
    exact (bigTheta_collapse stdLadder (by omega) 3).1
  have h3_pos : (0 : O) < theta stdΩ 2 0 (Ω₁ ^ Ω₁) :=
    zero_lt_one.trans_le (by simpa [stdΩ] using Omega_le_theta (by omega) stdLadder (α := Ω₁ ^ Ω₁))
  have h1_lt_3 : (1 : O) < theta stdΩ 2 0 (Ω₁ ^ Ω₁) := by
    have h0_eq : theta stdΩ 2 0 0 = 1 := theta_zero (by omega) stdLadder
    rw [← h0_eq]
    exact theta_lt_theta (by omega) (Ω₁_opow_pos Ω₁) h3_lt (Hull.lowβ h3_pos)
      (theta_std_two_zero_lt_Ω₁ (Hull.lowβ Ω₁_pos))
  exact theta_lt_theta (by omega) hlt_arg h3_lt
    (Ω₁_opow_omega_mem_C h1_lt_3) (theta_std_two_zero_opow_omega ▸ svo_lt_Ω₁)

/-- **Strict placement below `θ²₀`:**
    `bigTheta stdΩ 2 3 0 < thetaSup stdΩ 2 0`. -/
theorem bigTheta_std_two_three_zero_lt_thetaSup :
    bigTheta stdΩ 2 3 0 < thetaSup stdΩ 2 0 := by
  have h31_lt : bigTheta stdΩ 2 3 1 < Ω₂ := (bigTheta_collapse stdLadder (by omega) 3).1
  have h41_eq : bigTheta stdΩ 2 4 1 = theta stdΩ 2 1 (bigTheta stdΩ 2 3 1) := by
    rw [bigTheta_top (by omega), bigTheta_top (by omega)]
    rfl
  have hlt_arg : bigTheta stdΩ 2 3 1 < bigTheta stdΩ 2 4 1 := by
    rw [h41_eq]
    exact lt_theta (by omega) stdLadder h31_lt
  have h30_eq : bigTheta stdΩ 2 3 0 = theta stdΩ 2 0 (bigTheta stdΩ 2 3 1) :=
    bigTheta_of_lt (by omega)
  have h40_eq : bigTheta stdΩ 2 4 0 = theta stdΩ 2 0 (bigTheta stdΩ 2 4 1) :=
    bigTheta_of_lt (by omega)
  have h30_lt_40 : bigTheta stdΩ 2 3 0 < bigTheta stdΩ 2 4 0 := by
    rw [h30_eq, h40_eq]
    exact theta_lt_theta (by omega) hlt_arg
      (h40_eq ▸ (bigTheta_collapse stdLadder (by omega) 4).1)
      ((bigTheta_collapse stdLadder (by omega) 3).2 0 (by omega) _ _)
      (h30_eq ▸ (bigTheta_collapse stdLadder (by omega) 3).1)
  exact h30_lt_40.trans_le (Ordinal.le_iSup (fun k => bigTheta stdΩ 2 k 0) 4)

/-- **Full strict tower below `oneInf stdΩ`:**
    `smallVeblenOrdinal < bigTheta stdΩ 2 3 0 < thetaSup stdΩ 2 0 ≤ oneInf stdΩ`. -/
theorem svo_lt_oneInf : smallVeblenOrdinal < oneInf stdΩ :=
  (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup).trans_le
    (Ordinal.le_iSup (fun n => thetaSup stdΩ (n + 1) 0) 1)

/-! ### 6. `< ε₀` sanity checks via `R1Calculator` (`by decide`) -/

section R1SanityChecks

open R1Calculator

private def nZero : NONote := ⟨.zero, by decide⟩
private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.1 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd nOne.1 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.1 1 .zero, by decide⟩

theorem r1_sanity_endpoint_zero : endpoint nZero.val = nZero.val := by decide
theorem r1_sanity_endpoint_one : endpoint nOne.val = nOne.val := by decide
theorem r1_sanity_endpoint_omega : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1_sanity_interval_one_one : intervalCheck nOne nOne = true := by decide
theorem r1_sanity_interval_omega_omegaPlus1 : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1_sanity_interval_omega_omegaSq : intervalCheck nOmega nOmegaSq = false := by decide

end R1SanityChecks

end LogicUnity.CrossRepo.HeightThetaSvo

#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_one_formula
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_one_mul_add
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_one_mul_nat
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_one_mul_omega
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_one_sq
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.bigTheta_std_two_three_one
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_one_lt_opow_omega_iff
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.V_le_theta_poly
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_poly_le_V_succ
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_zero_opow_nat
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_zero_opow_omega
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_zero_opow_nat_lt_canonicalAnswer
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_zero_opow_omega_le_canonicalAnswer
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.theta_std_two_zero_opow_omega_le_coreBound
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.bigTheta_std_two_three_zero_eq
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.svo_lt_bigTheta_std_two_three_zero
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.bigTheta_std_two_three_zero_lt_thetaSup
#print axioms LogicUnity.CrossRepo.HeightThetaSvo.svo_lt_oneInf
