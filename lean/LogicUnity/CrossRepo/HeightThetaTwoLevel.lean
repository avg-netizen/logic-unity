import LogicUnity.CrossRepo.Wilken2021R2Bridge
import LogicUnity.CrossRepo.RnLimitAtoms
import LogicUnity.CrossRepo.RoadmapHeight
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.FixedPoint
import R1Calculator

/-!
# HEIGHT: Exact Second-Level `Wilken2021.theta stdΩ 2 0` Calibration

Advances `ROADMAP.md` active target **HEIGHT** (`coreBound = Wilken2021.oneInf stdΩ`
via `RoadmapHeight.internal_test`):

1. **Closure of `stdΩ 1 = ω₁` under `ω ^ ·` and `ε_ ·`:**
   - `opow_omega_lt_stdΩ_one`: `∀ α < stdΩ 1, ω ^ α < stdΩ 1`.
   - `epsilon_lt_stdΩ_one`: `∀ α < stdΩ 1, ε_ α < stdΩ 1`.

2. **Complete closed-form evaluation of `theta stdΩ 2 0` below `Ω₁ = ω₁`:**
   - `isEpsAddNat η := ∃ α, ω ^ α = α ∧ ∃ k : ℕ, η = α + k`
   - `epsShift η := if isEpsAddNat η then η + 1 else η`
   - `theta_std_two_zero_eq_opow_shift`:
     `∀ η < stdΩ 1, theta stdΩ 2 0 η = ω ^ (epsShift η)`
   - Special cases:
     - `theta_std_two_zero_lt_eps0`: `∀ η < ε_ 0, theta stdΩ 2 0 η = ω ^ η`
     - `theta_std_two_zero_eps_add_nat`: `theta stdΩ 2 0 (ε_ α + k) = ε_ α * ω ^ (k + 1)`
     - `theta_std_two_zero_eps_add_omega`: `theta stdΩ 2 0 (ε_ α + ω) = ε_ α * ω ^ ω`

3. **Exact evaluation of `theta stdΩ 2 0 (stdΩ 1 + α) = ε_ α`:**
   - `theta_std_two_zero_Omega1_eq_eps0`: `theta stdΩ 2 0 (stdΩ 1) = ε_ 0`.
   - `bigTheta_std_two_one_zero_eq_eps0`: `bigTheta stdΩ 2 1 0 = ε_ 0`.
   - `theta_std_two_zero_Omega1_add_eq_eps`:
     `∀ α < ε_ 0, theta stdΩ 2 0 (stdΩ 1 + α) = ε_ α`.
   - `theta_std_two_zero_Omega1_add_omega_eq_eps_omega`:
     `theta stdΩ 2 0 (stdΩ 1 + ω) = ε_ ω`.

4. **Bridge to `RoadmapHeight.Stops` and `coreBound`:**
   - `stops_theta_std_two_zero_Omega1_add_omega`:
     `RoadmapHeight.Stops R (theta stdΩ 2 0 (stdΩ 1 + ω))` unconditionally in pure `R₂`.
   - `theta_std_two_zero_Omega1_add_omega_le_coreBound`:
     `theta stdΩ 2 0 (stdΩ 1 + ω) ≤ coreBound`.
   - `bigTheta_std_two_one_zero_lt_coreBound`:
     `bigTheta stdΩ 2 1 0 < coreBound`.

5. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightThetaTwoLevel

open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.RoadmapHeight (Stops stops_upper)
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Closure of `stdΩ 1 = ω₁` under `ω ^ ·` and `ε_ ·` -/

theorem omega0_lt_stdΩ_one : (ω : O) < stdΩ 1 := by
  rw [← stdLadder.card_ord 0, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]
  exact stdLadder.aleph0_lt 0

theorem opow_omega_lt_stdΩ_one {α : O} (h : α < stdΩ 1) : ω ^ α < stdΩ 1 := by
  have := isPrincipal_opow_ord (stdLadder.regular 0).aleph0_le
    (by rw [stdLadder.card_ord 0]; exact omega0_lt_stdΩ_one)
    (by rw [stdLadder.card_ord 0]; exact h)
  simpa [stdLadder.card_ord 0] using this

theorem epsStep_lt_stdΩ_one {x : O} (hx : x < stdΩ 1) :
    (⨆ k : ℕ, (fun y : O => ω ^ y)^[k] x) < stdΩ 1 := by
  refine stdLadder.iSup_nat_lt fun k => ?_
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply' (f := fun y : O => ω ^ y)]
    exact opow_omega_lt_stdΩ_one ih

theorem isPrincipal_add_of_opow_eq {α : O} (h : ω ^ α = α) : IsPrincipal (· + ·) α := by
  rw [← h]
  exact isPrincipal_add_omega0_opow α

theorem mul_nat_lt_of_principal_add {ξ a : O} (hP : IsPrincipal (· + ·) ξ)
    (ha : a < ξ) : ∀ n : ℕ, a * (n : O) < ξ := by
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact (bot_le : (0 : O) ≤ a).trans_lt ha
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact hP ih ha

theorem mul_omega_le_of_principal_add {ξ a : O} (hP : IsPrincipal (· + ·) ξ)
    (ha : a < ξ) : a * ω ≤ ξ := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · by_contra! hlt
    have hq : ξ / a < ω := (Ordinal.lt_mul_iff_div_lt ha0).1 hlt
    obtain ⟨n, hn⟩ := lt_omega0.1 hq
    have h1 : ξ < a * ((n : O) + 1) := by
      have := Ordinal.lt_mul_succ_div ξ ha0
      rwa [hn] at this
    have h2 : a * ((n + 1 : ℕ) : O) < ξ := mul_nat_lt_of_principal_add hP ha (n + 1)
    push_cast at h2
    exact (h1.trans h2).false

theorem isSuccLimit_of_isEps {α : O} (hα : ω ^ α = α) : Order.IsSuccLimit α := by
  have hpos : 0 < α := by
    by_contra h0
    have : α = 0 := le_antisymm (not_lt.1 h0) bot_le
    subst this
    simp at hα
  refine ⟨?_, ?_⟩
  · rw [not_isMin_iff]
    exact ⟨0, hpos⟩
  · intro b hb
    have hlt : b < α := hb.lt
    have hP : IsPrincipal (· + ·) α := isPrincipal_add_of_opow_eq hα
    have h1 : (1 : O) < α := (Order.one_le_iff_pos.2 hpos).lt_of_ne (by
      intro h; rw [← h] at hα; rw [opow_one] at hα; exact one_lt_omega0.ne' hα)
    exact hb.2 (lt_add_one b) (hP hlt h1)

theorem eps_lt_eps {a b : O} (h : a < b) : ε_ a < ε_ b := by
  rw [epsilon_eq_deriv, epsilon_eq_deriv]
  exact (isNormal_deriv (fun x => ω ^ x)).strictMono h

theorem eps_le_eps {a b : O} (h : a ≤ b) : ε_ a ≤ ε_ b := by
  rw [epsilon_eq_deriv, epsilon_eq_deriv]
  exact (isNormal_deriv (fun x => ω ^ x)).monotone h

theorem eps_le_of_omega0_opow_le_and_lt {α x : O}
    (hfix : ω ^ x ≤ x) (hprev : ∀ β < α, ε_ β < x) : ε_ α ≤ x := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
  · exact epsilon_zero_le_of_omega0_opow_le hfix
  · rw [Order.succ_eq_add_one, epsilon_eq_deriv, deriv_add_one]
    have h1 : ε_ β + 1 ≤ x := Order.add_one_le_iff.2 (hprev β (lt_add_one β))
    have h2 : nfp (fun y : O => ω ^ y) (ε_ β + 1) ≤ x := by
      unfold nfp
      refine Ordinal.iSup_le fun l => ?_
      induction l with
      | nil => simpa [nfpFamily] using h1
      | cons _ l ih =>
        exact ((opow_le_opow_iff_right one_lt_omega0).2 ih).trans hfix
    simpa [epsilon_eq_deriv] using h2
  · rw [epsilon_eq_deriv]
    have hη : sSup (Set.Iio α) = α := hlim.sSup_Iio
    have hbdd : BddAbove (Set.Iio α) := ⟨α, fun _ h => h.le⟩
    rw [← hη, (isNormal_deriv (fun y : O => ω ^ y)).map_sSup ⟨0, hlim.bot_lt⟩ hbdd]
    refine csSup_le (Set.Nonempty.image _ ⟨0, hlim.bot_lt⟩) ?_
    rintro _ ⟨β, hβ, rfl⟩
    rw [← epsilon_eq_deriv]
    exact (hprev β hβ).le

theorem epsilon_lt_stdΩ_one : ∀ α : O, α < stdΩ 1 → ε_ α < stdΩ 1 := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro hα
    let S : Set O := (fun β => ε_ β + 1) '' Set.Iio α
    have hS_lt : sSup S < stdΩ 1 := by
      refine Ordinal.sSup_lt_of_lt_cof ?_ ?_
      · rw [← Ordinal.lift_cof, stdLadder.cof_eq 0]
        refine (Cardinal.mk_image_le).trans_lt ?_
        rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
        exact stdLadder.card_lt_of_lt hα
      · rintro _ ⟨β, hβ, rfl⟩
        exact stdLadder.add_one_lt (IH β hβ (hβ.trans hα))
    let x : O := ⨆ k : ℕ, (fun y : O => ω ^ y)^[k] (sSup S)
    have hx_lt : x < stdΩ 1 := epsStep_lt_stdΩ_one hS_lt
    have hx_fix : ω ^ x ≤ x := by
      have hbdd : BddAbove (Set.range fun k : ℕ => (fun y : O => ω ^ y)^[k] (sSup S)) :=
        ⟨stdΩ 1, by
          rintro _ ⟨k, rfl⟩
          exact (Ordinal.le_iSup (fun k : ℕ => (fun y : O => ω ^ y)^[k] (sSup S)) k).trans hx_lt.le⟩
      rw [(isNormal_opow one_lt_omega0).map_iSup hbdd]
      refine Ordinal.iSup_le fun k => ?_
      rw [← Function.iterate_succ_apply' (f := fun y : O => ω ^ y)]
      exact Ordinal.le_iSup (fun k : ℕ => (fun y : O => ω ^ y)^[k] (sSup S)) (k + 1)
    have hprev : ∀ β < α, ε_ β < x := fun β hβ =>
      have hbdd : BddAbove S := ⟨stdΩ 1, by
        rintro _ ⟨γ, hγ, rfl⟩
        exact (stdLadder.add_one_lt (IH γ hγ (hγ.trans hα))).le⟩
      (lt_add_one (ε_ β)).trans_le
        ((le_csSup hbdd ⟨β, hβ, rfl⟩).trans
          (Ordinal.le_iSup (fun k : ℕ => (fun y : O => ω ^ y)^[k] (sSup S)) 0))
    exact (eps_le_of_omega0_opow_le_and_lt hx_fix hprev).trans_lt hx_lt

/-! ### 2. `epsShift` and exact evaluation of `theta stdΩ 2 0` below `stdΩ 1` -/

def isEpsAddNat (η : O) : Prop :=
  ∃ α : O, ω ^ α = α ∧ ∃ k : ℕ, η = α + (k : O)

noncomputable def epsShift (η : O) : O :=
  if isEpsAddNat η then η + 1 else η

theorem le_epsShift (η : O) : η ≤ epsShift η := by
  unfold epsShift
  split_ifs
  · exact (lt_add_one η).le
  · exact le_rfl

theorem lt_opow_epsShift (η : O) : η < ω ^ (epsShift η) := by
  unfold epsShift
  split_ifs with h
  · exact (lt_add_one η).trans_le (right_le_opow (η + 1) one_lt_omega0)
  · rcases (right_le_opow η one_lt_omega0).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd ⟨η, heq.symm, 0, by simp⟩ h

theorem epsShift_lt_of_isEps {α η : O} (hα : ω ^ α = α) (hη : η < α) : epsShift η < α := by
  have hlim : Order.IsSuccLimit α := isSuccLimit_of_isEps hα
  unfold epsShift
  split_ifs
  · simpa [Order.succ_eq_add_one] using hlim.succ_lt hη
  · exact hη

theorem epsShift_strictMono : StrictMono epsShift := by
  intro a b hab
  unfold epsShift
  split_ifs with ha hb hb
  · exact (Order.add_one_le_iff.2 hab).trans_lt (lt_add_one b)
  · rcases (Order.add_one_le_iff.2 hab).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨α, hα, k, rfl⟩ := ha
      exact hb ⟨α, hα, k + 1, by push_cast; rw [← add_assoc, heq]⟩
  · exact hab.trans (lt_add_one b)
  · exact hab

theorem epsShift_lt_stdΩ_one {η : O} (hη : η < stdΩ 1) : epsShift η < stdΩ 1 := by
  unfold epsShift
  split_ifs
  · exact stdLadder.add_one_lt hη
  · exact hη

theorem opow_omega0_eq_sSup_of_limit {η : O} (hlim : Order.IsSuccLimit η) :
    ω ^ η = sSup ((fun ζ : O => ω ^ ζ) '' Set.Iio η) := by
  have hη : sSup (Set.Iio η) = η := hlim.sSup_Iio
  have hbdd : BddAbove (Set.Iio η) := ⟨η, fun _ h => h.le⟩
  calc ω ^ η = ω ^ (sSup (Set.Iio η)) := by rw [hη]
    _ = sSup ((fun ζ : O => ω ^ ζ) '' Set.Iio η) :=
      (isNormal_opow one_lt_omega0).map_sSup ⟨0, hlim.bot_lt⟩ hbdd

/-- Complete closed-form evaluation of `theta stdΩ 2 0` below `Ω₁ = ω₁`. -/
theorem theta_std_two_zero_eq_opow_shift :
    ∀ η : O, η < stdΩ 1 → theta stdΩ 2 0 η = ω ^ (epsShift η) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η IH =>
    intro hη
    have hltθ : theta stdΩ 2 0 η < stdΩ 1 :=
      theta_lt_of_lt (by decide : 0 < 2) stdLadder hη
    have hP_rhs : IsPrincipal (· + ·) (ω ^ (epsShift η)) :=
      isPrincipal_add_omega0_opow (epsShift η)
    apply le_antisymm
    · -- Upper bound: `ω ^ (epsShift η)` is a candidate for `theta stdΩ 2 0 η`.
      have hpowΩ : ω ^ (epsShift η) < stdΩ 1 :=
        opow_omega_lt_stdΩ_one (epsShift_lt_stdΩ_one hη)
      refine theta_le_of_candidate (by decide : 0 < 2)
        ⟨hpowΩ, ?_, Hull.lowβ (lt_opow_epsShift η)⟩
      intro x hx hxΩ
      have key : ∀ y, C stdΩ 2 0 η (ω ^ (epsShift η)) y →
          y < ω ^ (epsShift η) ∨ stdΩ 1 ≤ y := by
        intro y hy
        induction hy with
        | lowΩ h =>
          rw [stdΩ_zero] at h
          exact Or.inl (h.trans_le (Order.one_le_iff_ne_zero.2 (opow_pos _ omega0_pos).ne'))
        | lowβ h => exact Or.inl h
        | @add a b _ _ ih₁ ih₂ =>
          rcases ih₁ with h₁ | h₁
          · rcases ih₂ with h₂ | h₂
            · exact Or.inl (hP_rhs h₁ h₂)
            · exact Or.inr (le_add_left h₂)
          · exact Or.inr (le_add_right h₁)
        | @high k ξ hk hkn _ _ _ =>
          have hk1 : k = 1 := by omega
          subst hk1
          exact Or.inr (Omega_le_theta (by decide : 1 < 2) stdLadder)
        | @self ζ hζ _ _ =>
          rw [IH ζ hζ (hζ.trans hη)]
          exact Or.inl ((opow_lt_opow_iff_right one_lt_omega0).2 (epsShift_strictMono hζ))
      exact (key x hx).resolve_right (not_le.2 hxΩ)
    · -- Lower bound: `ω ^ (epsShift η) ≤ theta stdΩ 2 0 η`.
      set ξ := theta stdΩ 2 0 η
      have hP_ξ : IsPrincipal (· + ·) ξ := theta_principal (by decide : 0 < 2) stdLadder
      have hη_lt_ξ : η < ξ := lt_theta (by decide : 0 < 2) stdLadder hη
      have hself_lt : ∀ ζ < η, ω ^ (epsShift ζ) < ξ := by
        intro ζ hζ
        rw [← IH ζ hζ (hζ.trans hη)]
        exact theta_lt_theta (by decide : 0 < 2) hζ hltθ
          (Hull.lowβ (hζ.trans hη_lt_ξ))
          (theta_lt_of_lt (by decide : 0 < 2) stdLadder (hζ.trans hη))
      by_cases hcase : isEpsAddNat η
      · -- Case `η = α + k` with `ω ^ α = α`: `epsShift η = η + 1`.
        have hshift : epsShift η = η + 1 := by simp [epsShift, hcase]
        rw [hshift, opow_add_one]
        exact mul_omega_le_of_principal_add hP_ξ (by
          obtain ⟨α, hα, k, rfl⟩ := hcase
          cases k with
          | zero =>
            simpa [hα] using hη_lt_ξ
          | succ k =>
            have hprev : α + (k : O) < α + ((k + 1 : ℕ) : O) := by
              have hkn : (k : O) < ((k + 1 : ℕ) : O) := by exact_mod_cast Nat.lt_succ_self k
              exact (add_lt_add_iff_left α).2 hkn
            have hshift_prev : epsShift (α + (k : O)) = α + ((k + 1 : ℕ) : O) := by
              have hmem : isEpsAddNat (α + (k : O)) := ⟨α, hα, k, rfl⟩
              simp [epsShift, hmem, add_assoc]
            have := hself_lt (α + (k : O)) hprev
            rwa [hshift_prev] at this)
      · -- Case `¬ isEpsAddNat η`: `epsShift η = η`.
        have hshift : epsShift η = η := by simp [epsShift, hcase]
        rw [hshift]
        rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨ζ, rfl⟩ | hlim
        · simpa using Omega_le_theta (by decide : 0 < 2) stdLadder
        · rw [Order.succ_eq_add_one, opow_add_one]
          have hlt : ω ^ ζ < ξ :=
            ((opow_le_opow_iff_right one_lt_omega0).2 (le_epsShift ζ)).trans_lt
              (hself_lt ζ (by rw [Order.succ_eq_add_one]; exact lt_add_one ζ))
          exact mul_omega_le_of_principal_add hP_ξ hlt
        · rw [opow_omega0_eq_sSup_of_limit hlim]
          refine csSup_le (Set.Nonempty.image _ ⟨0, hlim.bot_lt⟩) ?_
          rintro _ ⟨ζ, hζ, rfl⟩
          exact ((opow_le_opow_iff_right one_lt_omega0).2 (le_epsShift ζ)).trans
            (hself_lt ζ hζ).le

theorem theta_std_two_zero_lt_eps0 {η : O} (hη : η < ε_ 0) :
    theta stdΩ 2 0 η = ω ^ η := by
  rw [theta_std_two_zero_eq_opow_shift η (hη.trans (epsilon_lt_stdΩ_one 0 (stdLadder.pos 1)))]
  have hnot : ¬ isEpsAddNat η := by
    rintro ⟨α, hα, k, rfl⟩
    have h0 : ε_ 0 ≤ α := epsilon_zero_le_of_omega0_opow_le hα.le
    exact hη.not_ge (h0.trans (le_self_add))
  simp [epsShift, hnot]

theorem theta_std_two_zero_eps_add_nat (α : O) (hα : α < stdΩ 1) (k : ℕ) :
    theta stdΩ 2 0 (ε_ α + (k : O)) = ε_ α * ω ^ ((k : O) + 1) := by
  have hεlt : ε_ α < stdΩ 1 := epsilon_lt_stdΩ_one α hα
  have hlt : ε_ α + (k : O) < stdΩ 1 := by
    induction k with
    | zero => simpa using hεlt
    | succ k ih =>
      push_cast
      rw [← add_assoc]
      exact stdLadder.add_one_lt ih
  rw [theta_std_two_zero_eq_opow_shift _ hlt]
  have hmem : isEpsAddNat (ε_ α + (k : O)) := ⟨ε_ α, omega0_opow_epsilon α, k, rfl⟩
  simp [epsShift, hmem, add_assoc, opow_add, omega0_opow_epsilon]

theorem omega_lt_eps0 : (ω : O) < ε_ 0 := by
  have h1 : (1 : O) < ε_ 0 := by
    rw [← omega0_opow_epsilon 0]
    have hpos : (0 : O) < ε_ 0 := by
      rw [← omega0_opow_epsilon 0]
      exact opow_pos _ omega0_pos
    exact (opow_zero ω).symm ▸ (opow_lt_opow_iff_right one_lt_omega0).2 hpos
  calc (ω : O) = ω ^ (1 : O) := (opow_one ω).symm
    _ < ω ^ (ε_ 0) := (opow_lt_opow_iff_right one_lt_omega0).2 h1
    _ = ε_ 0 := omega0_opow_epsilon 0

theorem theta_std_two_zero_eps_add_omega (α : O) (hα : α < stdΩ 1) :
    theta stdΩ 2 0 (ε_ α + ω) = ε_ α * ω ^ ω := by
  have hεlt : ε_ α < stdΩ 1 := epsilon_lt_stdΩ_one α hα
  have hlt : ε_ α + ω < stdΩ 1 := stdLadder.principal 1 hεlt omega0_lt_stdΩ_one
  rw [theta_std_two_zero_eq_opow_shift _ hlt]
  have hnot : ¬ isEpsAddNat (ε_ α + ω) := by
    rintro ⟨β, hβ, k, heq⟩
    by_cases hle : β ≤ ε_ α
    · have h1 : β + (k : O) ≤ ε_ α + (k : O) := add_le_add_left hle _
      have h2 : ε_ α + (k : O) < ε_ α + ω :=
        (add_lt_add_iff_left (ε_ α)).2 (natCast_lt_omega0 k)
      have h1' : ε_ α + ω ≤ ε_ α + (k : O) := by rwa [← heq] at h1
      exact not_lt_of_ge h1' h2
    · push Not at hle
      have h1 : ε_ (α + 1) ≤ β :=
        eps_le_of_omega0_opow_le_and_lt hβ.le fun γ hγ =>
          (eps_le_eps (Order.lt_add_one_iff.1 hγ)).trans_lt hle
      have h2 : ε_ α + ω < ε_ (α + 1) := by
        have hP : IsPrincipal (· + ·) (ε_ (α + 1)) :=
          isPrincipal_add_of_opow_eq (omega0_opow_epsilon (α + 1))
        exact hP (eps_lt_eps (lt_add_one α))
          (omega_lt_eps0.trans_le (eps_le_eps bot_le))
      have h3 : β ≤ ε_ α + ω := by rw [heq]; exact le_self_add
      exact (h2.trans_le h1).not_ge h3
  simp [epsShift, hnot, opow_add, omega0_opow_epsilon]

/-! ### 3. Exact evaluation of `theta stdΩ 2 0 (stdΩ 1 + α) = ε_ α` -/

theorem omega1_mem_C_two_zero (α β : O) :
    C stdΩ 2 0 α β (stdΩ 1) := by
  have h := Hull.high (Ω := stdΩ) (n := 2) (m := 0) (H := theta stdΩ 2) (g := theta stdΩ 2 0)
    (α := α) (β := β) (k := 1) (ξ := 0) (by decide) (by decide) (stdLadder.pos 3)
    (Hull.zero_mem stdLadder)
  rwa [theta_zero (by decide : 1 < 2) stdLadder] at h

theorem theta_std_two_zero_Omega1_add_eq_eps :
    ∀ α : O, α < ε_ 0 → theta stdΩ 2 0 (stdΩ 1 + α) = ε_ α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro hα
    have hαΩ : α < stdΩ 1 := hα.trans (epsilon_lt_stdΩ_one 0 (stdLadder.pos 1))
    have hεΩ : ε_ α < stdΩ 1 := epsilon_lt_stdΩ_one α hαΩ
    have hPε : IsPrincipal (· + ·) (ε_ α) := isPrincipal_add_of_opow_eq (omega0_opow_epsilon α)
    have hα_lt_ε : α < ε_ α := hα.trans_le (eps_le_eps bot_le)
    have hltθ : theta stdΩ 2 0 (stdΩ 1 + α) < stdΩ 1 :=
      theta_lt_of_mem_zero (by decide : 0 < 2) stdLadder
        ⟨α + 1, stdLadder.add_one_lt hαΩ,
          Hull.add (omega1_mem_C_two_zero 0 (α + 1)) (Hull.lowβ (lt_add_one α))⟩
    apply le_antisymm
    · -- Upper bound: `ε_ α` is a candidate for `theta stdΩ 2 0 (stdΩ 1 + α)`.
      refine theta_le_of_candidate (by decide : 0 < 2)
        ⟨hεΩ, ?_, Hull.add (omega1_mem_C_two_zero _ _) (Hull.lowβ hα_lt_ε)⟩
      intro x hx hxΩ
      have key : ∀ y, C stdΩ 2 0 (stdΩ 1 + α) (ε_ α) y → y < ε_ α ∨ stdΩ 1 ≤ y := by
        intro y hy
        induction hy with
        | lowΩ h =>
          rw [stdΩ_zero] at h
          exact Or.inl (h.trans_le (Order.one_le_iff_ne_zero.2 (by
            intro h0; have := omega0_opow_epsilon α; rw [h0] at this; simp at this)))
        | lowβ h => exact Or.inl h
        | @add a b _ _ ih₁ ih₂ =>
          rcases ih₁ with h₁ | h₁
          · rcases ih₂ with h₂ | h₂
            · exact Or.inl (hPε h₁ h₂)
            · exact Or.inr (le_add_left h₂)
          · exact Or.inr (le_add_right h₁)
        | @high k ξ hk hkn _ _ _ =>
          have hk1 : k = 1 := by omega
          subst hk1
          exact Or.inr (Omega_le_theta (by decide : 1 < 2) stdLadder)
        | @self ζ hζ _ ih =>
          by_cases hζΩ : ζ < stdΩ 1
          · have hζε : ζ < ε_ α := ih.resolve_right (not_le.2 hζΩ)
            rw [theta_std_two_zero_eq_opow_shift ζ hζΩ]
            have hsh : epsShift ζ < ε_ α := epsShift_lt_of_isEps (omega0_opow_epsilon α) hζε
            exact Or.inl (by
              rw [← omega0_opow_epsilon α]
              exact (opow_lt_opow_iff_right one_lt_omega0).2 hsh)
          · push Not at hζΩ
            have hβeq : stdΩ 1 + (ζ - stdΩ 1) = ζ := Ordinal.add_sub_cancel_of_le hζΩ
            have hβα : ζ - stdΩ 1 < α := by
              rw [← hβeq] at hζ
              exact lt_of_add_lt_add_left hζ
            rw [← hβeq, IH (ζ - stdΩ 1) hβα (hβα.trans hα)]
            exact Or.inl (eps_lt_eps hβα)
      exact (key x hx).resolve_right (not_le.2 hxΩ)
    · -- Lower bound: `ε_ α ≤ theta stdΩ 2 0 (stdΩ 1 + α)`.
      set ξ := theta stdΩ 2 0 (stdΩ 1 + α)
      have hspec := theta_spec (by decide : 0 < 2) hltθ
      have hfix : ω ^ ξ ≤ ξ := by
        have hlim : Order.IsSuccLimit ξ := by
          refine ⟨?_, ?_⟩
          · rw [not_isMin_iff]
            exact ⟨0, (show (0 : O) < 1 from zero_lt_one).trans_le
              (by simpa using Omega_le_theta (by decide : 0 < 2) stdLadder)⟩
          · intro b hb
            have hltΩ : b < stdΩ 1 := hb.lt.trans hltθ
            have hb_mem : C stdΩ 2 0 (stdΩ 1 + α) ξ (theta stdΩ 2 0 b) :=
              Hull.self (hltΩ.trans_le le_self_add) (Hull.lowβ hb.lt)
            have hb_lt : theta stdΩ 2 0 b < ξ :=
              hspec.2.1 _ hb_mem (theta_lt_of_lt (by decide : 0 < 2) stdLadder hltΩ)
            have hb_succ : b + 1 ≤ theta stdΩ 2 0 b :=
              Order.add_one_le_iff.2 (lt_theta (by decide : 0 < 2) stdLadder hltΩ)
            exact hb.2 (lt_add_one b) (hb_succ.trans_lt hb_lt)
        rw [opow_omega0_eq_sSup_of_limit hlim]
        refine csSup_le (Set.Nonempty.image _ ⟨0, hlim.bot_lt⟩) ?_
        rintro _ ⟨ζ, hζ, rfl⟩
        have hζΩ : ζ < stdΩ 1 := hζ.trans hltθ
        have hζ_mem : C stdΩ 2 0 (stdΩ 1 + α) ξ (theta stdΩ 2 0 ζ) :=
          Hull.self (hζΩ.trans_le le_self_add) (Hull.lowβ hζ)
        have hζ_lt : theta stdΩ 2 0 ζ < ξ :=
          hspec.2.1 _ hζ_mem (theta_lt_of_lt (by decide : 0 < 2) stdLadder hζΩ)
        rw [theta_std_two_zero_eq_opow_shift ζ hζΩ] at hζ_lt
        exact ((opow_le_opow_iff_right one_lt_omega0).2 (le_epsShift ζ)).trans hζ_lt.le
      have hε0_le : ε_ 0 ≤ ξ := epsilon_zero_le_of_omega0_opow_le hfix
      refine eps_le_of_omega0_opow_le_and_lt hfix fun β hβ => ?_
      have hβ_lt_ξ : β < ξ := (hβ.trans hα).trans_le hε0_le
      have hβ_mem : C stdΩ 2 0 (stdΩ 1 + α) ξ (stdΩ 1 + β) :=
        Hull.add (omega1_mem_C_two_zero _ _) (Hull.lowβ hβ_lt_ξ)
      have hβ_lt : theta stdΩ 2 0 (stdΩ 1 + β) < ξ :=
        theta_lt_theta (by decide : 0 < 2) ((add_lt_add_iff_left _).2 hβ) hltθ hβ_mem
          (theta_lt_of_mem_zero (by decide : 0 < 2) stdLadder
            ⟨β + 1, stdLadder.add_one_lt ((hβ.trans hα).trans (epsilon_lt_stdΩ_one 0 (stdLadder.pos 1))),
              Hull.add (omega1_mem_C_two_zero 0 (β + 1)) (Hull.lowβ (lt_add_one β))⟩)
      rwa [IH β hβ (hβ.trans hα)] at hβ_lt

theorem theta_std_two_zero_Omega1_eq_eps0 : theta stdΩ 2 0 (stdΩ 1) = ε_ 0 := by
  have h0 : (0 : O) < ε_ 0 := omega0_pos.trans omega_lt_eps0
  simpa using theta_std_two_zero_Omega1_add_eq_eps 0 h0

theorem bigTheta_std_two_one_zero_eq_eps0 : bigTheta stdΩ 2 1 0 = ε_ 0 := by
  rw [bigTheta_of_lt (by decide : 0 + 1 < 2),
      bigTheta_top (by decide : ¬ 1 + 1 < 2)]
  simp only [Function.iterate_one]
  rw [theta_zero (by decide : 1 < 2) stdLadder]
  exact theta_std_two_zero_Omega1_eq_eps0

theorem theta_std_two_zero_Omega1_add_omega_eq_eps_omega :
    theta stdΩ 2 0 (stdΩ 1 + ω) = ε_ ω :=
  theta_std_two_zero_Omega1_add_eq_eps ω omega_lt_eps0

/-! ### 4. Bridge to `RoadmapHeight.Stops` and `coreBound` -/

section CoreBridge

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

theorem stops_theta_std_two_zero_Omega1_add_omega :
    Stops R (theta stdΩ 2 0 (stdΩ 1 + ω)) := by
  rw [theta_std_two_zero_Omega1_add_omega_eq_eps_omega]
  intro x hx
  obtain ⟨N, hN⟩ := RnLimitAtoms.lt_eps_omega_iff hx
  exact ⟨ε_ ((N + 1 : ℕ) : O), hN, eps_lt_eps (natCast_lt_omega0 (N + 1)),
    RnLimitAtoms.openWall_eps_nat hR N x hN _ le_rfl⟩

theorem theta_std_two_zero_Omega1_add_omega_le_coreBound :
    theta stdΩ 2 0 (stdΩ 1 + ω) ≤ coreBound :=
  stops_upper hR _ (stops_theta_std_two_zero_Omega1_add_omega hR)

theorem bigTheta_std_two_one_zero_lt_coreBound :
    bigTheta stdΩ 2 1 0 < coreBound := by
  rw [bigTheta_std_two_one_zero_eq_eps0]
  exact (eps_lt_eps omega0_pos).trans_le
    (by
      rw [← theta_std_two_zero_Omega1_add_omega_eq_eps_omega]
      exact theta_std_two_zero_Omega1_add_omega_le_coreBound hR)

end CoreBridge

/-! ### 5. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1Checks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩

theorem r1calc_endpoint_zero :
    endpoint .zero = .zero := by decide

theorem r1calc_endpoint_one :
    endpoint nOne.val = nOne.val := by decide

theorem r1calc_endpoint_omega :
    endpoint nOmega.val = nOmegaPlus1.val := by decide

theorem r1calc_endpoint_omega_sq :
    endpoint nOmegaSq.val = .oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero) := by decide

theorem r1calc_interval_omega_omegaPlus1 :
    intervalCheck nOmega nOmegaPlus1 = true := by decide

end R1Checks

end LogicUnity.CrossRepo.HeightThetaTwoLevel

#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.opow_omega_lt_stdΩ_one
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.epsilon_lt_stdΩ_one
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.epsShift_strictMono
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.theta_std_two_zero_eq_opow_shift
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.theta_std_two_zero_lt_eps0
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.theta_std_two_zero_eps_add_nat
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.theta_std_two_zero_eps_add_omega
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.theta_std_two_zero_Omega1_add_eq_eps
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.theta_std_two_zero_Omega1_eq_eps0
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.bigTheta_std_two_one_zero_eq_eps0
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.theta_std_two_zero_Omega1_add_omega_eq_eps_omega
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.stops_theta_std_two_zero_Omega1_add_omega
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.theta_std_two_zero_Omega1_add_omega_le_coreBound
#print axioms LogicUnity.CrossRepo.HeightThetaTwoLevel.bigTheta_std_two_one_zero_lt_coreBound
