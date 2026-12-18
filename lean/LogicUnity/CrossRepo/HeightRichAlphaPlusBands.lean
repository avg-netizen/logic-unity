import LogicUnity.CrossRepo.HeightRichTowerBands
import LogicUnity.CrossRepo.HeightRichChainUpper
import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.HeightStopsTerminalCaps
import LogicUnity.CrossRepo.HeightWitnessSplit
import R1Calculator

/-!
# HEIGHT (`Rich` direction): Exact `alphaPlus` vs `nextEps` Tower Dichotomy, `muTowerReference` Coordinate Structure, and Sharp `BHO`-Band Placement

Advances `ROADMAP.md` Queue 1 (**HEIGHT**, `C = W`, `Rich` direction) unconditionally against
repo HEAD `d9c248f`:

1. **Exact `alphaPlus` vs `nextEps` dichotomy along Wilken's tower `towerID n = thetaSup stdΩ (n + 1) 0`:**
   - `alphaPlus_towerID_zero_eq_nextEps`: at `n = 0` (`towerID 0 = ε₀`),
     `alphaPlus stdΩ (towerID 0) = nextEps (towerID 0) = ε₁`.
   - `alphaPlus_towerID_succ_nextEps_closed`: for every `n : ℕ`, `alphaPlus stdΩ (towerID (n + 1))`
     is closed under `nextEps` (`∀ x < alphaPlus stdΩ (towerID (n + 1)), nextEps x < alphaPlus stdΩ (towerID (n + 1))`),
     hence is a true epsilon limit (strictly above `nextEps (towerID (n + 1)) * (ω + 1)`).
   - `towerID_succ_nextEps_closed`: every `towerID (n + 1)` is closed under `nextEps`.

2. **Exact level-1 `baseΩ` evaluation and `muTowerReference` coordinate structure:**
   - `theta_baseΩ_one_zero_eq_opow`: for any epsilon number `a` and `η < nextEps a`,
     `theta (baseΩ a) 1 0 η = ω ^ (a + η)`.
   - `thetaSup_baseΩ_one_zero_eq_nextEps` & `nest_baseΩ_one_zero_eq_nextEps`:
     `thetaSup (baseΩ a) 1 0 = nextEps a` and `nest (baseΩ a) 1 0 = nextEps a`.
   - `muTowerReference_one_one`: `muTowerReference 1 1 = [towerID 0]`.
   - `muTowerReference_one_two`: `muTowerReference 1 2 = [towerID 1, nextEps (towerID 1)]`.
   - `muTowerReference_tail_nextEps`: for every `IsE1 t` and `n : ℕ`, the final two entries of
     `muTowerReference t (n + 2)` have the form `[a, nextEps a]`.
   - `eval_muTowerReference_one_two_in_BHO_band`:
     `towerID 1 < eval (muTowerReference 1 2) < alphaPlus stdΩ (towerID 1) < towerID 2`.

3. **Exact `chainValue 3` band-placement equivalences & sharp `BHO`-band bound (pure `R₂`):**
   - `chainValue_three_lt_alphaPlus_towerID_succ_iff`:
     `chainValue 3 < alphaPlus stdΩ (towerID (n + 1)) ↔ nativeChainIndex 1 < alphaPlus stdΩ (towerID (n + 1))`.
   - `chainValue_three_lt_towerID_succ_iff`:
     `chainValue 3 < towerID (n + 1) ↔ nativeChainIndex 1 < towerID (n + 1)`.
   - `chainValue_three_in_BHO_band_of_le_BHO`:
     `nativeChainIndex 1 ≤ towerID 1 → chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) < alphaPlus stdΩ (towerID 1) < towerID 2`.
   - `chainValue_three_in_exact_BHO_band_of_eq_BHO`:
     `nativeChainIndex 1 = towerID 1 → towerID 1 < nextEps (towerID 1) < chainValue 3 = nextEps (towerID 1) * (ω + 1) < alphaPlus stdΩ (towerID 1) < towerID 2`.

4. **`alphaPlus`-band and `nextEps`-tower equivalences for `Rich R (oneInf stdΩ)`:**
   - `rich_oneInf_iff_forall_exists_alphaPlus`:
     `Rich R (oneInf stdΩ) ↔ ∀ d, ∃ m, chainValue (d + 2) < alphaPlus stdΩ (towerID m)`.
   - `rich_oneInf_iff_forall_exists_nextEps_towerID`:
     `Rich R (oneInf stdΩ) ↔ ∀ d, ∃ m, chainValue (d + 2) < nextEps (towerID (m + 1))`.
   - `rich_oneInf_iff_forall_exists_alphaPlus_kappaRoot`:
     `Rich R (oneInf stdΩ) ↔ ∀ d, ∃ m, kappaVal R (nativeChainIndex d) < alphaPlus stdΩ (towerID m)`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.HeightRichAlphaPlusBands

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.DotWilkenHeight (towerID nativeChainIndex towerID_eq_thetaSup
  towerID_lt_W iSup_towerID)
open LogicUnity.CrossRepo.DotWilkenHeightTowerDescent (muTowerReference muTowerReference_length
  nest_epsilon_generic)
open LogicUnity.CrossRepo.HeightRichTowerBands (alphaPlus_towerID_eq towerID_lt_alphaPlus_towerID
  alphaPlus_towerID_lt_succ alphaPlus_towerID_lt_oneInf isEps_alphaPlus_towerID
  nest_one_add_one_lt_thetaLimSup eval_muTowerReference_take_in_band
  eval_muTowerReference_take_one wilken_tower_band_vertices)
open LogicUnity.CrossRepo.HeightRichChainUpper (rich_oneInf_iff_forall_exists_towerID_chainValue
  rich_oneInf_iff_forall_exists_towerID_kappaRoot)
open LogicUnity.CrossRepo.HeightTowerLocChains (Omega_le_nest nest_lt_thetaLimSup
  thetaSup_eq_thetaLim_nest isEps_thetaSup one_lt_thetaSup)
open LogicUnity.CrossRepo.HeightWitnessSplit (thetaSup_std_one_zero_eq_eps0 eps0_lt_std_Omega_one)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps
  nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.NativeMuFirstLevel (chainValue_three)
open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.RoadmapHeight (Rich)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "Ω₁" => stdΩ 1

/-! ### Section 1: Exact `alphaPlus` vs `nextEps` Dichotomy Along Wilken's Tower -/

section AlphaPlusNextEpsDichotomy

/-- `nest stdΩ 1 1 = Ω₁`. -/
theorem nest_std_one_one : nest stdΩ 1 1 = Ω₁ := by
  have h1 : nest stdΩ 1 1 = bigTheta stdΩ 2 1 1 := nest_eq stdLadder (by omega)
  rw [h1, bigTheta_top (by decide : ¬ (1 + 1 < 2))]
  simp only [Function.iterate_one]
  exact theta_zero (by decide : 1 < 2) stdLadder

/-- `towerID 0 = ε₀`. -/
theorem towerID_zero_eq_eps0 : towerID 0 = ε_ 0 := by
  rw [towerID_eq_thetaSup, thetaSup_std_one_zero_eq_eps0]

/-- `nextEps` is monotone. -/
private theorem nextEps_mono {a b : O} (h : a ≤ b) : nextEps a ≤ nextEps b :=
  nextEps_le_of_lt_eps (h.trans_lt (lt_nextEps b)) (nextEps_isEps b)

/-- `nextEps (ε_ 0) = ε_ 1`. -/
theorem nextEps_eps0_eq_eps1 : nextEps (ε_ 0) = ε_ 1 := by
  have hv1 : Ordinal.veblen (1 : O) = Ordinal.deriv (fun x : O => ω ^ x) := by
    rw [show (1 : O) = 0 + 1 by simp, Ordinal.veblen_add_one, Ordinal.veblen_zero]
  change Ordinal.nfp (fun x : O => ω ^ x) (Ordinal.veblen 1 0 + 1) = Ordinal.veblen 1 1
  rw [hv1, show (1 : O) = Order.succ (0 : O) by simp, Ordinal.deriv_succ]
  simp [Order.succ_eq_add_one]

/-- `theta stdΩ 2 0 (Ω₁ + 1) ≤ nextEps (ε_ 0)`. -/
private theorem theta_two_zero_Omega_add_one_le_nextEps_eps0 :
    theta stdΩ 2 0 (Ω₁ + 1) ≤ nextEps (ε_ 0) := by
  set E₁ := nextEps (ε_ 0) with hE₁_def
  have hE₁_eps : (ω : O) ^ E₁ = E₁ := nextEps_isEps (ε_ 0)
  have hE₁_lt_Ω₁ : E₁ < Ω₁ := by
    rw [hE₁_def, nextEps_eps0_eq_eps1]
    have h1 : (ε_ 1 : O) < thetaSup stdΩ 2 0 := by
      have h0 : (ε_ 0 : O) < thetaSup stdΩ 2 0 := by
        rw [← thetaSup_std_one_zero_eq_eps0]
        exact thetaSup_lt_succ stdLadder (Nat.zero_lt_one)
      have hlt : (ε_ 0 : O) < alphaPlus stdΩ (towerID 0) :=
        towerID_zero_eq_eps0 ▸ towerID_lt_alphaPlus_towerID 0
      have hle : (ε_ 1 : O) ≤ alphaPlus stdΩ (towerID 0) := by
        rw [← nextEps_eps0_eq_eps1]
        exact nextEps_le_of_lt_eps hlt (isEps_alphaPlus_towerID 0)
      exact hle.trans_lt (by simpa [towerID_eq_thetaSup] using alphaPlus_towerID_lt_succ 0)
    exact h1.trans (thetaSup_lt stdLadder (by decide : 0 < 2))
  have hP : IsPrincipal (· + ·) E₁ := principal_of_eps hE₁_eps
  have h1_lt : (1 : O) < E₁ := one_lt_of_eps hE₁_eps
  have hΩ_lt : Ω₁ < Ω₁ + 1 := lt_add_one Ω₁
  have hθΩ : theta stdΩ 2 0 Ω₁ = ε_ 0 := by
    have h1 : bigTheta stdΩ 2 1 0 = theta stdΩ 2 0 Ω₁ := by
      rw [bigTheta_of_lt (by decide : 0 + 1 < 2),
          bigTheta_top (by decide : ¬ (1 + 1 < 2))]
      simp only [Function.iterate_one]
      rw [theta_zero (by decide : 1 < 2) stdLadder]
    have h2 : nest stdΩ 1 0 = bigTheta stdΩ 2 1 0 := nest_eq stdLadder (by omega)
    have h3 : nest stdΩ 1 0 = thetaSup stdΩ 1 0 := (thetaSup_eq_nest stdLadder (by omega)).symm
    rw [← h1, ← h2, h3, thetaSup_std_one_zero_eq_eps0]
  have hC_key : ∀ y, C stdΩ 2 0 (Ω₁ + 1) E₁ y → y < E₁ ∨ Ω₁ ≤ y := by
    intro y hy
    induction hy with
    | lowΩ h =>
      rw [stdΩ_zero] at h
      exact Or.inl (h.trans h1_lt)
    | lowβ h => exact Or.inl h
    | @add a b _ _ ih₁ ih₂ =>
      rcases ih₁ with h₁ | h₁
      · rcases ih₂ with h₂ | h₂
        · exact Or.inl (hP h₁ h₂)
        · exact Or.inr (le_add_left h₂)
      · exact Or.inr (le_add_right h₁)
    | @high k x hk hkn _ _ _ =>
      have hk1 : k = 1 := by omega
      subst hk1
      exact Or.inr (Omega_le_theta (by decide : 1 < 2) stdLadder)
    | @self ξ hξ _ ih =>
      rcases Order.lt_add_one_iff.mp hξ |>.lt_or_eq with hlt | rfl
      · have hξ_lt : ξ < E₁ := ih.resolve_right (not_le.2 hlt)
        have hθ_le : theta stdΩ 2 0 ξ ≤ ω ^ (stdΩ 0 + ξ + 1) :=
          theta_le_opow (by decide : 0 < 2) stdLadder hlt
        have harg : stdΩ 0 + ξ + 1 < E₁ := by
          rw [stdΩ_zero]
          exact hP (hP h1_lt hξ_lt) h1_lt
        have hpow : (ω : O) ^ (stdΩ 0 + ξ + 1) < E₁ := by
          rw [← hE₁_eps]
          exact (opow_lt_opow_iff_right one_lt_omega0).2 harg
        exact Or.inl (hθ_le.trans_lt hpow)
      · rw [hθΩ]
        exact Or.inl (lt_nextEps (ε_ 0))
  have hΩ_mem : C stdΩ 2 0 (Ω₁ + 1) E₁ Ω₁ := by
    have h0 : C stdΩ 2 0 (Ω₁ + 1) E₁ 0 := Hull.lowβ (zero_lt_one.trans h1_lt)
    have hθ0 : theta stdΩ 2 1 0 = Ω₁ := theta_zero (by decide : 1 < 2) stdLadder
    have hmem : C stdΩ 2 0 (Ω₁ + 1) E₁ (theta stdΩ 2 1 0) :=
      Hull.high (by decide : 0 < 1) (by decide : 1 < 2)
        (zero_lt_one.trans (one_lt_omega0.trans (omega0_lt_Omega_succ stdLadder))) h0
    rwa [hθ0] at hmem
  have h1_mem : C stdΩ 2 0 (Ω₁ + 1) E₁ 1 := Hull.lowβ h1_lt
  refine theta_le_of_candidate (by decide : 0 < 2) ⟨hE₁_lt_Ω₁, ?_, Hull.add hΩ_mem h1_mem⟩
  intro x hx hxΩ
  exact (hC_key x hx).resolve_right (not_le.2 hxΩ)

/-- **Exact `n = 0` coincidence:** at `towerID 0 = ε₀`, `alphaPlus stdΩ (towerID 0) = nextEps (towerID 0) = ε₁`. -/
theorem alphaPlus_towerID_zero_eq_nextEps :
    alphaPlus stdΩ (towerID 0) = nextEps (towerID 0) := by
  apply le_antisymm
  · rw [alphaPlus_towerID_eq 0, nest_std_one_one, towerID_zero_eq_eps0]
    have h2 : Ω₁ + 1 < thetaSup stdΩ 2 1 := by
      have h1 : Ω₁ + 1 < nest stdΩ 2 1 := by
        simpa [nest_std_one_one] using HeightRichTowerBands.nest_one_add_one_lt_succ 0
      rwa [thetaSup_eq_nest stdLadder (by decide : 1 < 2)]
    rw [thetaLim_eq_of_lt_dom stdLadder (by decide : 0 < 2) h2]
    exact theta_two_zero_Omega_add_one_le_nextEps_eps0
  · exact nextEps_le_of_lt_eps (towerID_lt_alphaPlus_towerID 0) (isEps_alphaPlus_towerID 0)

/-- Corollary: `alphaPlus stdΩ (towerID 0) = ε₁`. -/
theorem alphaPlus_towerID_zero_eq_eps1 : alphaPlus stdΩ (towerID 0) = ε_ 1 := by
  rw [alphaPlus_towerID_zero_eq_nextEps, towerID_zero_eq_eps0, nextEps_eps0_eq_eps1]

/-- `TLim stdΩ 1 Ω₁`. -/
private theorem tLim_one_Omega_one : TLim stdΩ 1 Ω₁ := by
  rw [← thetaLim_zero stdLadder 1]
  exact .high le_rfl (stdLadder.pos (1 + 2)) (.lowΩ (stdLadder.pos 1))

/-- `starLim stdΩ 0 Ω₁ = 0`. -/
private theorem starLim_zero_Omega_one : starLim stdΩ 0 Ω₁ = 0 := by
  rcases starLim_mem stdLadder tLim_one_Omega_one with h | ⟨hs, -, hge, hlt⟩
  · exact h
  · exfalso
    rw [← thetaLim_zero stdLadder 1] at hs
    rcases Sub.app_cases stdLadder hs (stdLadder.pos 2 |>.trans (Omega_lt_thetaLimSup stdLadder 1)) with heq | ⟨_, hs0⟩
    · rw [thetaLim_zero stdLadder 1] at heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    · rw [thetaLim_zero stdLadder 1] at hs0
      have hpos : (0 : O) < starLim stdΩ 0 Ω₁ :=
        (stdLadder.pos 0).trans_le hge
      have hle0 : ∀ x, Sub stdΩ 1 (starLim stdΩ 0 Ω₁) x → x = 0 → starLim stdΩ 0 Ω₁ ≤ 0 := by
        intro x hx
        induction hx with
        | refl => intro h; exact h.le
        | summand he _ _ _ =>
          intro h; subst h
          exact absurd (summand_le he) (not_le.2 (Ordinal.opow_pos _ omega0_pos))
        | app _ _ _ _ =>
          intro h; exact absurd h (thetaLim_pos stdLadder _ _).ne'
      exact hpos.not_ge (hle0 0 hs0 rfl)

/-- Helper: for any `x < Ω₁` with `ω ^ (x + 1) < Ω₁`,
`x < thetaLim stdΩ 0 (Ω₁ + ω ^ (x + 1))`. -/
private theorem lt_thetaLim_Omega_add_opow_succ {x : O}
    (hpow_lt_Ω₁ : (ω : O) ^ (x + 1) < Ω₁)
    (hγ_dom : Ω₁ + (ω : O) ^ (x + 1) < thetaLimSup stdΩ 1) :
    x < thetaLim stdΩ 0 (Ω₁ + (ω : O) ^ (x + 1)) := by
  have h1_le_pow : stdΩ 0 ≤ (ω : O) ^ (x + 1) := by
    rw [stdΩ_zero]
    exact Order.one_le_iff_pos.2 (Ordinal.opow_pos (x + 1) omega0_pos)
  have hT_pow : TLim stdΩ 1 ((ω : O) ^ (x + 1)) := .lowΩ hpow_lt_Ω₁
  have hs_pow : Summand (x + 1) ((ω : O) ^ (x + 1)) := by
    unfold Summand
    rw [mod_eq_of_lt ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one (x + 1)))]
  have hs : Summand (x + 1) (Ω₁ + (ω : O) ^ (x + 1)) := by
    refine (summand_split stdLadder (m := 1)).2 ?_
    show Summand (x + 1) ((Ω₁ + (ω : O) ^ (x + 1)) % Ω₁)
    rw [(lvl_split0 stdLadder dvd_rfl hpow_lt_Ω₁).2]
    exact hs_pow
  have hsub : Sub stdΩ 1 ((ω : O) ^ (x + 1)) (Ω₁ + (ω : O) ^ (x + 1)) :=
    Sub.of_summand hs Sub.refl
  have hle_star : (ω : O) ^ (x + 1) ≤ starLim stdΩ 0 (Ω₁ + (ω : O) ^ (x + 1)) :=
    le_starLim (m := 0) stdLadder (TLim.add tLim_one_Omega_one hT_pow)
      ⟨hsub, isPrincipal_add_omega0_opow (x + 1), h1_le_pow, hpow_lt_Ω₁⟩
  have hstar_lt : starLim stdΩ 0 (Ω₁ + (ω : O) ^ (x + 1)) <
      thetaLim stdΩ 0 (Ω₁ + (ω : O) ^ (x + 1)) :=
    starLim_lt_thetaLim (m := 0) stdLadder hγ_dom
  exact lt_trans (lt_of_lt_of_le (lt_add_one x) ((right_le_opow (x + 1) one_lt_omega0).trans hle_star))
    hstar_lt

/-- **Exact `n ≥ 1` epsilon-limit theorem:** for every `n : ℕ`, `alphaPlus stdΩ (towerID (n + 1))`
is closed under `nextEps` (`∀ x < alphaPlus stdΩ (towerID (n + 1)), nextEps x < alphaPlus stdΩ (towerID (n + 1))`). -/
theorem alphaPlus_towerID_succ_nextEps_closed (n : ℕ) {x : O}
    (hx : x < alphaPlus stdΩ (towerID (n + 1))) :
    nextEps x < alphaPlus stdΩ (towerID (n + 1)) := by
  set B := alphaPlus stdΩ (towerID (n + 1)) with hB_def
  have hB_eps : IsEps B := isEps_alphaPlus_towerID (n + 1)
  have hB_eq : (ω : O) ^ B = B := hB_eps
  have hB_lim : Order.IsSuccLimit B := by
    rw [← hB_eq]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans (one_lt_of_eps hB_eps)).ne'
  have hx1_lt_B : x + 1 < B := hB_lim.add_one_lt hx
  have hpow_lt_B : (ω : O) ^ (x + 1) < B := by
    rw [← hB_eq]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 hx1_lt_B
  have hpow_lt_Ω₁ : (ω : O) ^ (x + 1) < Ω₁ :=
    hpow_lt_B.trans ((alphaPlus_towerID_lt_oneInf (n + 1)).trans (oneInf_lt stdLadder))
  set γ := Ω₁ + (ω : O) ^ (x + 1) with hγ_def
  have hΩ_lt_nest : Ω₁ < nest stdΩ (n + 2) 1 :=
    Omega_le_nest.trans_lt (HeightRichTowerBands.nest_one_lt_succ n)
  have hnest_add : IsPrincipal (· + ·) (nest stdΩ (n + 2) 1) :=
    principal_of_eps (nest_epsilon_generic stdLadder (by omega)).1
  have hγ_lt_arg : γ < nest stdΩ (n + 2) 1 + 1 :=
    (hnest_add hΩ_lt_nest (hpow_lt_Ω₁.trans hΩ_lt_nest)).trans (lt_add_one _)
  have hγ_dom : γ < thetaLimSup stdΩ 1 :=
    hγ_lt_arg.trans (nest_one_add_one_lt_thetaLimSup (n + 1))
  have hT_pow : TLim stdΩ 1 ((ω : O) ^ (x + 1)) := .lowΩ hpow_lt_Ω₁
  have hstar_γ : starLim stdΩ 0 γ < B := by
    have hle := starLim_add_le stdLadder tLim_one_Omega_one hT_pow
    rw [starLim_zero_Omega_one] at hle
    exact hle.trans_lt (max_lt (zero_lt_one.trans (one_lt_of_eps hB_eps))
      ((starLim_le_self stdLadder hT_pow hpow_lt_Ω₁).trans_lt hpow_lt_B))
  have hθγ_lt_B : thetaLim stdΩ 0 γ < B := by
    have hstar_γ' : starLim stdΩ 0 γ < thetaLim stdΩ 0 (nest stdΩ (n + 2) 1 + 1) := by
      simpa [hB_def, alphaPlus_towerID_eq (n + 1)] using hstar_γ
    rw [hB_def, alphaPlus_towerID_eq (n + 1)]
    exact (thetaLim_lt_thetaLim_iff stdLadder hγ_dom (nest_one_add_one_lt_thetaLimSup (n + 1))).2
      (Or.inl ⟨hγ_lt_arg, hstar_γ'⟩)
  have hθγ_eps : IsEps (thetaLim stdΩ 0 γ) :=
    ((thetaLim_epsilon_iff stdLadder hγ_dom).2 le_self_add).1
  have hx_lt_θγ : x < thetaLim stdΩ 0 γ := lt_thetaLim_Omega_add_opow_succ hpow_lt_Ω₁ hγ_dom
  exact (nextEps_le_of_lt_eps hx_lt_θγ hθγ_eps).trans_lt hθγ_lt_B

/-- **Strict separation for all `n ≥ 1`:** `nextEps (towerID (n + 1)) < alphaPlus stdΩ (towerID (n + 1))`. -/
theorem nextEps_lt_alphaPlus_towerID_succ (n : ℕ) :
    nextEps (towerID (n + 1)) < alphaPlus stdΩ (towerID (n + 1)) :=
  alphaPlus_towerID_succ_nextEps_closed n (towerID_lt_alphaPlus_towerID (n + 1))

/-- **Sharp multiplicative bound for all `n ≥ 1`:**
`nextEps (towerID (n + 1)) * (ω + 1) < alphaPlus stdΩ (towerID (n + 1)) < towerID (n + 2)`. -/
theorem nextEps_towerID_succ_mul_lt_alphaPlus (n : ℕ) :
    nextEps (towerID (n + 1)) * (ω + 1) < alphaPlus stdΩ (towerID (n + 1)) ∧
    alphaPlus stdΩ (towerID (n + 1)) < towerID (n + 2) := by
  have hlt := nextEps_lt_alphaPlus_towerID_succ n
  have hB_eps : IsEps (alphaPlus stdΩ (towerID (n + 1))) := isEps_alphaPlus_towerID (n + 1)
  have hB_mul : IsPrincipal (· * ·) (alphaPlus stdΩ (towerID (n + 1))) := by
    have h : (ω : O) ^ ((ω : O) ^ alphaPlus stdΩ (towerID (n + 1))) = alphaPlus stdΩ (towerID (n + 1)) := by
      rw [hB_eps, hB_eps]
    exact h ▸ Ordinal.isPrincipal_mul_omega0_opow_opow (alphaPlus stdΩ (towerID (n + 1)))
  have hω1_lt : (ω + 1 : O) < alphaPlus stdΩ (towerID (n + 1)) := by
    have hω : (ω : O) < alphaPlus stdΩ (towerID (n + 1)) := by
      have h1 : (1 : O) < alphaPlus stdΩ (towerID (n + 1)) := one_lt_of_eps hB_eps
      have hpow : (ω : O) ^ (1 : O) < (ω : O) ^ alphaPlus stdΩ (towerID (n + 1)) :=
        (opow_lt_opow_iff_right one_lt_omega0).2 h1
      have hB_eq : (ω : O) ^ alphaPlus stdΩ (towerID (n + 1)) = alphaPlus stdΩ (towerID (n + 1)) := hB_eps
      rw [opow_one, hB_eq] at hpow
      exact hpow
    have hlim : Order.IsSuccLimit (alphaPlus stdΩ (towerID (n + 1))) := by
      rw [← hB_eps]
      exact isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans (one_lt_of_eps hB_eps)).ne'
    exact hlim.add_one_lt hω
  exact ⟨hB_mul hlt hω1_lt, alphaPlus_towerID_lt_succ (n + 1)⟩

/-- Every `towerID (n + 1)` is closed under `nextEps`. -/
theorem towerID_succ_nextEps_closed (n : ℕ) {x : O} (hx : x < towerID (n + 1)) :
    nextEps x < towerID (n + 1) := by
  have hT_eps : IsEps (towerID (n + 1)) := by
    rw [towerID_eq_thetaSup]; exact isEps_thetaSup (n + 1)
  have hT_eq : (ω : O) ^ towerID (n + 1) = towerID (n + 1) := hT_eps
  have hT_lim : Order.IsSuccLimit (towerID (n + 1)) := by
    rw [← hT_eq]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans (one_lt_of_eps hT_eps)).ne'
  have hx1_lt_T : x + 1 < towerID (n + 1) := hT_lim.add_one_lt hx
  have hpow_lt_T : (ω : O) ^ (x + 1) < towerID (n + 1) := by
    rw [← hT_eq]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 hx1_lt_T
  have hpow_lt_Ω₁ : (ω : O) ^ (x + 1) < Ω₁ :=
    hpow_lt_T.trans ((towerID_lt_W (n + 1)).trans (oneInf_lt stdLadder))
  set γ := Ω₁ + (ω : O) ^ (x + 1) with hγ_def
  have hΩ_lt_nest : Ω₁ < nest stdΩ (n + 2) 1 :=
    Omega_le_nest.trans_lt (HeightRichTowerBands.nest_one_lt_succ n)
  have hnest_add : IsPrincipal (· + ·) (nest stdΩ (n + 2) 1) :=
    principal_of_eps (nest_epsilon_generic stdLadder (by omega)).1
  have hγ_lt_nest : γ < nest stdΩ (n + 2) 1 :=
    hnest_add hΩ_lt_nest (hpow_lt_Ω₁.trans hΩ_lt_nest)
  have hγ_dom : γ < thetaLimSup stdΩ 1 :=
    hγ_lt_nest.trans (nest_lt_thetaLimSup (by omega))
  have hT_pow : TLim stdΩ 1 ((ω : O) ^ (x + 1)) := .lowΩ hpow_lt_Ω₁
  have hstar_γ : starLim stdΩ 0 γ < towerID (n + 1) := by
    have hle := starLim_add_le stdLadder tLim_one_Omega_one hT_pow
    rw [starLim_zero_Omega_one] at hle
    exact hle.trans_lt (max_lt (zero_lt_one.trans (one_lt_of_eps hT_eps))
      ((starLim_le_self stdLadder hT_pow hpow_lt_Ω₁).trans_lt hpow_lt_T))
  have hθγ_lt_T : thetaLim stdΩ 0 γ < towerID (n + 1) := by
    rw [towerID_eq_thetaSup, thetaSup_eq_thetaLim_nest (n + 1)]
    exact (thetaLim_lt_thetaLim_iff stdLadder hγ_dom (nest_lt_thetaLimSup (by omega))).2
      (Or.inl ⟨hγ_lt_nest, by simpa [towerID_eq_thetaSup, thetaSup_eq_thetaLim_nest] using hstar_γ⟩)
  have hθγ_eps : IsEps (thetaLim stdΩ 0 γ) :=
    ((thetaLim_epsilon_iff stdLadder hγ_dom).2 le_self_add).1
  have hx_lt_θγ : x < thetaLim stdΩ 0 γ := lt_thetaLim_Omega_add_opow_succ hpow_lt_Ω₁ hγ_dom
  exact (nextEps_le_of_lt_eps hx_lt_θγ hθγ_eps).trans_lt hθγ_lt_T

end AlphaPlusNextEpsDichotomy

/-! ### Section 2: Exact Level-1 `baseΩ` Evaluation and `muTowerReference` Coordinate Structure -/

section BaseOmegaAndMuTower

/-- Auxiliary: for any `t < Ω₁`, `baseCard t = Cardinal.aleph0` and `baseΩ t (k + 1) = stdΩ (k + 1)`. -/
private theorem baseΩ_succ_eq_stdΩ {t : O} (ht : t < Ω₁) (k : ℕ) :
    baseΩ t (k + 1) = stdΩ (k + 1) := by
  have ht_card : t.card ≤ Cardinal.aleph0 := by
    have h1 : t < (Order.succ (Cardinal.aleph0 : Cardinal.{0})).ord := by
      have hΩ : Ω₁ = (Order.succ (Cardinal.aleph0 : Cardinal.{0})).ord := by
        calc Ω₁ = stdΩ 1 := rfl
          _ = (Cardinal.aleph (1 : Ordinal.{0})).ord := by simp [stdΩ_succ, Ordinal.omega]
          _ = (Order.succ (Cardinal.aleph0 : Cardinal.{0})).ord := by
            rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
      rwa [hΩ] at ht
    exact Order.lt_succ_iff.1 (Cardinal.lt_ord.1 h1)
  have hbc : baseCard t = Cardinal.aleph0 := max_eq_left ht_card
  change (Order.succ^[k + 1] (baseCard t)).ord = stdΩ (k + 1)
  rw [hbc, iterate_succ_aleph0, stdΩ_succ, Nat.cast_add, Nat.cast_one]
  simp [Ordinal.omega]

/-- Auxiliary: `baseΩ 1 = stdΩ`. -/
private theorem baseΩ_one_eq_stdΩ : baseΩ 1 = stdΩ := by
  funext i
  cases i with
  | zero => rfl
  | succ k =>
    have h1 : (1 : O) < Ω₁ := by
      have h0 : thetaSup stdΩ 1 0 < Ω₁ := by
        rw [← towerID_eq_thetaSup]
        exact (towerID_lt_W 0).trans (oneInf_lt stdLadder)
      exact (one_lt_of_eps (isEps_thetaSup 0)).trans h0
    exact baseΩ_succ_eq_stdΩ h1 k

/-- Auxiliary: for an epsilon number `a < Ω₁`, `nextEps a < Ω₁`. -/
private theorem nextEps_lt_Omega_one {a : O} (ha : IsEps a) (ha1 : a < Ω₁) :
    nextEps a < Ω₁ := by
  have hL : Ladder (baseΩ a) := baseLadder (.inr ha)
  have hne := nest_epsilon_generic hL (by omega : (0 : ℕ) < 1)
  have ha_lt : a < nest (baseΩ a) 1 0 := by
    have h := hne.2
    rwa [baseΩ_zero] at h
  have hle : nextEps a ≤ nest (baseΩ a) 1 0 := nextEps_le_of_lt_eps ha_lt hne.1
  have hlt1 : nest (baseΩ a) 1 0 < baseΩ a 1 := by
    rw [← thetaSup_eq_nest hL (by omega)]
    exact (Ordinal.le_iSup (fun k => thetaSup (baseΩ a) (k + 1) 0) 0).trans_lt (oneInf_lt hL)
  rw [baseΩ_succ_eq_stdΩ ha1 0] at hlt1
  exact hle.trans_lt hlt1

/-- For any epsilon number `a < Ω₁` and any `η < nextEps a`,
`theta (baseΩ a) 1 0 η = ω ^ (a + η)`. -/
theorem theta_baseΩ_one_zero_eq_opow {a : O} (ha : IsEps a) (ha1 : a < Ω₁) :
    ∀ η : O, η < nextEps a → theta (baseΩ a) 1 0 η = ω ^ (a + η) := by
  have hL : Ladder (baseΩ a) := baseLadder (.inr ha)
  have hnext_lt : nextEps a < baseΩ a 1 := by
    rw [baseΩ_succ_eq_stdΩ ha1 0]
    exact nextEps_lt_Omega_one ha ha1
  have hnext_eps : (ω : O) ^ nextEps a = nextEps a := nextEps_isEps a
  have hnext_add : IsPrincipal (· + ·) (nextEps a) := principal_of_eps hnext_eps
  intro η
  induction η using WellFoundedLT.induction with
  | ind η IH =>
    intro hη
    have hltη : η < baseΩ a 1 := hη.trans hnext_lt
    have hltθ : theta (baseΩ a) 1 0 η < baseΩ a 1 := theta_lt_of_lt Nat.zero_lt_one hL hltη
    have hP : IsPrincipal (· + ·) (ω ^ (a + η)) := isPrincipal_add_omega0_opow (a + η)
    have hη_lt_pow : η < ω ^ (a + η) := by
      by_contra! hle
      have hpow_le : ω ^ η ≤ η :=
        (opow_le_opow_right omega0_pos le_add_self).trans hle
      have hη_eps : ω ^ η = η := le_antisymm hpow_le (right_le_opow η one_lt_omega0)
      rcases lt_or_ge a η with haη | hηa
      · exact hη.not_ge (nextEps_le_of_lt_eps haη hη_eps)
      · have ha_lt_pow : a < ω ^ (a + η) := by
          rcases eq_zero_or_pos η with rfl | hηpos
          · exfalso
            have : a ≤ 0 := by
              rw [add_zero, ha] at hle
              exact hle
            exact (zero_lt_one.trans (one_lt_of_eps ha)).not_ge this
          · calc
              a = ω ^ a := ha.symm
              _ < ω ^ (a + η) := (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_of_pos_right a hηpos)
        exact ha_lt_pow.not_ge (hle.trans hηa)
    apply le_antisymm
    · have hpow_lt : ω ^ (a + η) < baseΩ a 1 := by
        have hsum_lt : a + η < nextEps a := hnext_add (lt_nextEps a) hη
        have hpow_next : ω ^ (a + η) < nextEps a := by
          rw [← hnext_eps]
          exact (opow_lt_opow_iff_right one_lt_omega0).2 hsum_lt
        exact hpow_next.trans hnext_lt
      refine theta_le_of_candidate Nat.zero_lt_one ⟨hpow_lt, ?_, Hull.lowβ hη_lt_pow⟩
      intro x hx hxΩ
      have key : ∀ y, C (baseΩ a) 1 0 η (ω ^ (a + η)) y → y < ω ^ (a + η) ∨ baseΩ a 1 ≤ y := by
        intro y hy
        induction hy with
        | lowΩ h =>
          rw [baseΩ_zero] at h
          have ha_le : a ≤ ω ^ (a + η) := calc
            a = ω ^ a := ha.symm
            _ ≤ ω ^ (a + η) := opow_le_opow_right omega0_pos le_self_add
          exact Or.inl (h.trans_le ha_le)
        | lowβ h => exact Or.inl h
        | @add u v _ _ ih₁ ih₂ =>
          rcases ih₁ with h₁ | h₁
          · rcases ih₂ with h₂ | h₂
            · exact Or.inl (hP h₁ h₂)
            · exact Or.inr (le_add_left h₂)
          · exact Or.inr (le_add_right h₁)
        | high hk hkn _ _ _ => omega
        | @self ξ hξ _ _ =>
          rw [IH ξ hξ (hξ.trans hη)]
          exact Or.inl ((opow_lt_opow_iff_right one_lt_omega0).2 ((add_lt_add_iff_left a).2 hξ))
      exact (key x hx).resolve_right (not_le.2 hxΩ)
    · have hpos : 0 < theta (baseΩ a) 1 0 η :=
        (zero_lt_one.trans (one_lt_of_eps ha)).trans_le
          ((baseΩ_zero a) ▸ Omega_le_theta Nat.zero_lt_one hL)
      obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1
        (theta_principal Nat.zero_lt_one hL)).resolve_left hpos.ne'
      dsimp only at he
      have ha_le_e : a ≤ e := by
        have ha_le_θ : a ≤ ω ^ e := by
          rw [he]; exact (baseΩ_zero a) ▸ Omega_le_theta Nat.zero_lt_one hL
        rw [← ha] at ha_le_θ
        exact (opow_le_opow_iff_right one_lt_omega0).1 ha_le_θ
      obtain ⟨r, rfl⟩ := exists_add_of_le ha_le_e
      rw [← he]
      refine (opow_le_opow_iff_right one_lt_omega0).2 ((add_le_add_iff_left a).2 ?_)
      have hη_lt_θ : η < theta (baseΩ a) 1 0 η := lt_theta Nat.zero_lt_one hL hltη
      by_contra! hr_lt_η
      have hlt_pow : ω ^ (a + r) < theta (baseΩ a) 1 0 η := by
        rw [← IH r hr_lt_η (hr_lt_η.trans hη)]
        exact theta_lt_theta Nat.zero_lt_one hr_lt_η hltθ
          (Hull.lowβ (hr_lt_η.trans hη_lt_θ))
          (theta_lt_of_lt Nat.zero_lt_one hL (hr_lt_η.trans hltη))
      exact hlt_pow.ne he

/-- **Exact level-1 `baseΩ` supremum:** for any epsilon number `a < Ω₁`,
`thetaSup (baseΩ a) 1 0 = nextEps a`. -/
theorem thetaSup_baseΩ_one_zero_eq_nextEps {a : O} (ha : IsEps a) (ha1 : a < Ω₁) :
    thetaSup (baseΩ a) 1 0 = nextEps a := by
  have hL : Ladder (baseΩ a) := baseLadder (.inr ha)
  have hnext_eps : (ω : O) ^ nextEps a = nextEps a := nextEps_isEps a
  have hnext_add : IsPrincipal (· + ·) (nextEps a) := principal_of_eps hnext_eps
  have hstep : ∀ k : ℕ, bigTheta (baseΩ a) 1 k 0 < nextEps a := by
    intro k
    rw [bigTheta_top (by omega)]
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact zero_lt_one.trans (one_lt_of_eps (nextEps_isEps a))
    | succ k ih =>
      rw [Function.iterate_succ_apply', theta_baseΩ_one_zero_eq_opow ha ha1 _ ih]
      rw [← hnext_eps]
      exact (opow_lt_opow_iff_right one_lt_omega0).2 (hnext_add (lt_nextEps a) ih)
  apply le_antisymm
  · exact Ordinal.iSup_le fun k => (hstep k).le
  · have hsup_eps : (ω : O) ^ thetaSup (baseΩ a) 1 0 = thetaSup (baseΩ a) 1 0 := by
      rw [thetaSup_eq_nest hL (by omega)]
      exact (nest_epsilon_generic hL (by omega : 0 < 1)).1
    have ha_lt_sup : a < thetaSup (baseΩ a) 1 0 := by
      rw [thetaSup_eq_nest hL (by omega)]
      have h := (nest_epsilon_generic hL (by omega : 0 < 1)).2
      rwa [baseΩ_zero] at h
    exact nextEps_le_of_lt_eps ha_lt_sup hsup_eps

/-- **Exact level-1 `baseΩ` nest:** `nest (baseΩ a) 1 0 = nextEps a` for any epsilon `a < Ω₁`. -/
theorem nest_baseΩ_one_zero_eq_nextEps {a : O} (ha : IsEps a) (ha1 : a < Ω₁) :
    nest (baseΩ a) 1 0 = nextEps a := by
  rw [← thetaSup_eq_nest (baseLadder (.inr ha)) (by omega)]
  exact thetaSup_baseΩ_one_zero_eq_nextEps ha ha1

/-- `muTowerReference 1 1 = [towerID 0]` (`= [ε₀]`). -/
theorem muTowerReference_one_one : muTowerReference 1 1 = [towerID 0] := by
  simp only [muTowerReference, towerID_eq_thetaSup]
  congr 1
  rw [baseΩ_one_eq_stdΩ, thetaSup_eq_nest stdLadder (by omega)]

/-- **`muTowerReference 1 2 = [towerID 1, nextEps (towerID 1)]`** (`= [BHO, BHO⁺]`). -/
theorem muTowerReference_one_two :
    muTowerReference 1 2 = [towerID 1, nextEps (towerID 1)] := by
  have ha : nest (baseΩ 1) 2 0 = towerID 1 := by
    rw [baseΩ_one_eq_stdΩ, towerID_eq_thetaSup, thetaSup_eq_nest stdLadder (by omega)]
  have hBHO_eps : IsEps (towerID 1) := by
    rw [towerID_eq_thetaSup]; exact isEps_thetaSup 1
  have hBHO_lt : towerID 1 < Ω₁ := (towerID_lt_W 1).trans (oneInf_lt stdLadder)
  simp only [muTowerReference, ha]
  rw [nest_baseΩ_one_zero_eq_nextEps hBHO_eps hBHO_lt]

/-- For every `t` with `IsE1 t` (`t = 1` or `IsEps t`, `t < Ω₁`) and every `n : ℕ`,
the final two entries of `muTowerReference t (n + 2)` have the form `[a, nextEps a]`. -/
theorem muTowerReference_tail_nextEps :
    ∀ (n : ℕ) (t : O), IsE1 t → t < Ω₁ →
      ∃ pre : List O, ∃ a : O, IsEps a ∧ a < Ω₁ ∧
        muTowerReference t (n + 2) = pre ++ [a, nextEps a]
  | 0, t, ht, ht1 => by
    let a := nest (baseΩ t) 2 0
    have ha_eps : IsEps a := (nest_epsilon_generic (baseLadder ht) (by omega)).1
    have ha_lt : a < Ω₁ := by
      have h1 : a < baseΩ t 1 := by
        have hq : a = thetaSup (baseΩ t) 2 0 :=
          (thetaSup_eq_nest (baseLadder ht) (by omega)).symm
        rw [hq]
        exact (Ordinal.le_iSup (fun k => thetaSup (baseΩ t) (k + 1) 0) 1).trans_lt
          (oneInf_lt (baseLadder ht))
      rwa [baseΩ_succ_eq_stdΩ ht1 0] at h1
    refine ⟨[], a, ha_eps, ha_lt, ?_⟩
    simp only [List.nil_append, muTowerReference]
    rw [nest_baseΩ_one_zero_eq_nextEps ha_eps ha_lt]
  | n + 1, t, ht, ht1 => by
    let a₀ := nest (baseΩ t) (n + 3) 0
    have ha₀_eps : IsEps a₀ := (nest_epsilon_generic (baseLadder ht) (by omega)).1
    have ha₀_lt : a₀ < Ω₁ := by
      have h1 : a₀ < baseΩ t 1 := by
        have hq : a₀ = thetaSup (baseΩ t) (n + 3) 0 :=
          (thetaSup_eq_nest (baseLadder ht) (by omega)).symm
        rw [hq]
        exact (Ordinal.le_iSup (fun k => thetaSup (baseΩ t) (k + 1) 0) (n + 2)).trans_lt
          (oneInf_lt (baseLadder ht))
      rwa [baseΩ_succ_eq_stdΩ ht1 0] at h1
    obtain ⟨pre, a, ha_eps, ha_lt, heq⟩ :=
      muTowerReference_tail_nextEps n a₀ (.inr ha₀_eps) ha₀_lt
    refine ⟨a₀ :: pre, a, ha_eps, ha_lt, ?_⟩
    change a₀ :: muTowerReference a₀ (n + 2) = a₀ :: (pre ++ [a, nextEps a])
    rw [heq]

/-- **Exact `BHO`-band placement of `eval (muTowerReference 1 2)`:**
`towerID 1 < eval [towerID 1, nextEps (towerID 1)] < alphaPlus stdΩ (towerID 1) < towerID 2`. -/
theorem eval_muTowerReference_one_two_in_BHO_band :
    towerID 1 < eval (muTowerReference 1 2) ∧
    eval (muTowerReference 1 2) < alphaPlus stdΩ (towerID 1) ∧
    eval (muTowerReference 1 2) < towerID 2 := by
  have hband := wilken_tower_band_vertices 1
  have hlt01 : eval ((muTowerReference 1 2).take 1) < eval ((muTowerReference 1 2).take 2) :=
    hband.2.1 (show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide)
  rw [eval_muTowerReference_take_one 1] at hlt01
  have htake2 : (muTowerReference 1 2).take 2 = muTowerReference 1 2 :=
    List.take_of_length_le (muTowerReference_length 1 2).le
  rw [htake2] at hlt01
  have hin := eval_muTowerReference_take_in_band 1 (k := 2) (by omega) le_rfl
  dsimp only at hin
  rw [htake2] at hin
  exact ⟨hlt01, hin.2.2.1, hin.2.2.2.1⟩

end BaseOmegaAndMuTower

/-! ### Section 3: Exact `chainValue 3` Band-Placement Equivalences & Sharp `BHO`-Band Bound -/

section ChainValueThreeBands

/-- Helper: if `E` is an epsilon number closed under `nextEps`, then
`nextEps α * (ω + 1) < E ↔ α < E`. -/
private theorem nextEps_mul_lt_iff_of_nextEps_closed {E α : O}
    (hE_eps : IsEps E) (hE_closed : ∀ x < E, nextEps x < E) :
    nextEps α * (ω + 1) < E ↔ α < E := by
  have hE_eq : (ω : O) ^ E = E := hE_eps
  have hE_mul : IsPrincipal (· * ·) E := by
    have h : (ω : O) ^ ((ω : O) ^ E) = E := by rw [hE_eq, hE_eq]
    exact h ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E
  have hω1_lt : (ω + 1 : O) < E := by
    have hω : (ω : O) < E := by
      have h1 : (1 : O) < E := one_lt_of_eps hE_eps
      have hpow : (ω : O) ^ (1 : O) < (ω : O) ^ E := (opow_lt_opow_iff_right one_lt_omega0).2 h1
      rw [opow_one, hE_eq] at hpow
      exact hpow
    have hlim : Order.IsSuccLimit E := by
      rw [← hE_eq]
      exact isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans (one_lt_of_eps hE_eps)).ne'
    exact hlim.add_one_lt hω
  constructor
  · intro h
    have h1 : α < nextEps α := lt_nextEps α
    have h2 : nextEps α ≤ nextEps α * (ω + 1) :=
      Ordinal.le_mul_left (nextEps α) ((zero_lt_one.trans one_lt_omega0).trans (lt_add_one ω))
    exact (h1.trans_le h2).trans h
  · intro h
    exact hE_mul (hE_closed α h) hω1_lt

/-- **Exact `alphaPlus`-band equivalence for `chainValue 3` (all `n ≥ 0`):**
`chainValue 3 < alphaPlus stdΩ (towerID (n + 1)) ↔ nativeChainIndex 1 < alphaPlus stdΩ (towerID (n + 1))`. -/
theorem chainValue_three_lt_alphaPlus_towerID_succ_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) :
    chainValue 3 < alphaPlus stdΩ (towerID (n + 1)) ↔
      nativeChainIndex 1 < alphaPlus stdΩ (towerID (n + 1)) := by
  rw [chainValue_three hR]
  exact nextEps_mul_lt_iff_of_nextEps_closed (isEps_alphaPlus_towerID (n + 1))
    (fun _ hx => alphaPlus_towerID_succ_nextEps_closed n hx)

/-- **Exact `towerID`-level equivalence for `chainValue 3` (all `n ≥ 0`):**
`chainValue 3 < towerID (n + 1) ↔ nativeChainIndex 1 < towerID (n + 1)`. -/
theorem chainValue_three_lt_towerID_succ_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) :
    chainValue 3 < towerID (n + 1) ↔ nativeChainIndex 1 < towerID (n + 1) := by
  rw [chainValue_three hR]
  have hT_eps : IsEps (towerID (n + 1)) := by
    rw [towerID_eq_thetaSup]; exact isEps_thetaSup (n + 1)
  exact nextEps_mul_lt_iff_of_nextEps_closed hT_eps
    (fun _ hx => towerID_succ_nextEps_closed n hx)

/-- **Sharp `BHO`-band placement for `chainValue 3`:**
if `nativeChainIndex 1 ≤ towerID 1` (`BHO`), then `chainValue 3` lies strictly inside the `BHO`
band below `alphaPlus stdΩ (towerID 1) < towerID 2` (a full tower level sharper than
`HeightRichTowerBands`'s `[towerID 2, alphaPlus (towerID 2))` band). -/
theorem chainValue_three_in_BHO_band_of_le_BHO {R : Rows} (hR : presents (· ≤ 2) false R)
    (hle : nativeChainIndex 1 ≤ towerID 1) :
    chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) ∧
    nextEps (towerID 1) * (ω + 1) < alphaPlus stdΩ (towerID 1) ∧
    chainValue 3 < alphaPlus stdΩ (towerID 1) ∧
    chainValue 3 < towerID 2 := by
  have hcv : chainValue 3 = nextEps (nativeChainIndex 1) * (ω + 1) := chainValue_three hR
  have h1 : chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) := by
    rw [hcv]
    exact mul_le_mul_left (nextEps_mono hle) (ω + 1)
  have ⟨h2, h3⟩ := nextEps_towerID_succ_mul_lt_alphaPlus 0
  exact ⟨h1, h2, h1.trans_lt h2, (h1.trans_lt h2).trans h3⟩

/-- **Exact `BHO`-band pinning when `nativeChainIndex 1 = towerID 1`:** -/
theorem chainValue_three_in_exact_BHO_band_of_eq_BHO {R : Rows} (hR : presents (· ≤ 2) false R)
    (heq : nativeChainIndex 1 = towerID 1) :
    towerID 1 < nextEps (towerID 1) ∧
    nextEps (towerID 1) < chainValue 3 ∧
    chainValue 3 = nextEps (towerID 1) * (ω + 1) ∧
    chainValue 3 < alphaPlus stdΩ (towerID 1) ∧
    chainValue 3 < towerID 2 := by
  have hcv : chainValue 3 = nextEps (towerID 1) * (ω + 1) := by
    rw [chainValue_three hR, heq]
  have hpos : (0 : O) < nextEps (towerID 1) :=
    zero_lt_one.trans (one_lt_of_eps (nextEps_isEps (towerID 1)))
  have hlt : nextEps (towerID 1) < chainValue 3 := by
    rw [hcv]
    calc nextEps (towerID 1) = nextEps (towerID 1) * 1 := (mul_one _).symm
      _ < nextEps (towerID 1) * (ω + 1) :=
        (isNormal_mul_right hpos).strictMono (one_lt_omega0.trans (lt_add_one ω))
  have ⟨h2, h3⟩ := nextEps_towerID_succ_mul_lt_alphaPlus 0
  exact ⟨lt_nextEps (towerID 1), hlt, hcv, hcv ▸ h2, (hcv ▸ h2).trans h3⟩

end ChainValueThreeBands

/-! ### Section 4: `alphaPlus`-Band and `nextEps`-Tower Equivalences for `Rich R (oneInf stdΩ)` -/

section RichBandEquivalences

/-- **`Rich R (oneInf stdΩ)` via `alphaPlus` tower bands:**
`Rich R (oneInf stdΩ) ↔ ∀ d, ∃ m, chainValue (d + 2) < alphaPlus stdΩ (towerID m)`. -/
theorem rich_oneInf_iff_forall_exists_alphaPlus {R : Rows} (hR : presents (· ≤ 2) false R) :
    Rich R (oneInf stdΩ) ↔ ∀ d : ℕ, ∃ m : ℕ, chainValue (d + 2) < alphaPlus stdΩ (towerID m) := by
  rw [rich_oneInf_iff_forall_exists_towerID_chainValue hR]
  constructor
  · intro h d
    obtain ⟨m, hm⟩ := h d
    exact ⟨m, hm.trans (towerID_lt_alphaPlus_towerID m)⟩
  · intro h d
    obtain ⟨m, hm⟩ := h d
    exact ⟨m + 1, hm.trans (alphaPlus_towerID_lt_succ m)⟩

/-- **`Rich R (oneInf stdΩ)` via `nextEps (towerID (m + 1))`:**
`Rich R (oneInf stdΩ) ↔ ∀ d, ∃ m, chainValue (d + 2) < nextEps (towerID (m + 1))`. -/
theorem rich_oneInf_iff_forall_exists_nextEps_towerID {R : Rows} (hR : presents (· ≤ 2) false R) :
    Rich R (oneInf stdΩ) ↔
      ∀ d : ℕ, ∃ m : ℕ, chainValue (d + 2) < nextEps (towerID (m + 1)) := by
  rw [rich_oneInf_iff_forall_exists_towerID_chainValue hR]
  constructor
  · intro h d
    obtain ⟨m, hm⟩ := h d
    refine ⟨m, hm.trans ?_⟩
    have hstep : towerID m < towerID (m + 1) :=
      (towerID_lt_alphaPlus_towerID m).trans (alphaPlus_towerID_lt_succ m)
    exact hstep.trans (lt_nextEps (towerID (m + 1)))
  · intro h d
    obtain ⟨m, hm⟩ := h d
    exact ⟨m + 2, hm.trans ((nextEps_lt_alphaPlus_towerID_succ m).trans
      (alphaPlus_towerID_lt_succ (m + 1)))⟩

/-- **`Rich R (oneInf stdΩ)` via `kappaVal` roots below `alphaPlus stdΩ (towerID m)`:**
`Rich R (oneInf stdΩ) ↔ ∀ d, ∃ m, kappaVal R (nativeChainIndex d) < alphaPlus stdΩ (towerID m)`. -/
theorem rich_oneInf_iff_forall_exists_alphaPlus_kappaRoot {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    Rich R (oneInf stdΩ) ↔
      ∀ d : ℕ, ∃ m : ℕ, kappaVal R (nativeChainIndex d) < alphaPlus stdΩ (towerID m) := by
  rw [rich_oneInf_iff_forall_exists_towerID_kappaRoot hR]
  constructor
  · intro h d
    obtain ⟨m, hm⟩ := h d
    exact ⟨m, hm.trans (towerID_lt_alphaPlus_towerID m)⟩
  · intro h d
    obtain ⟨m, hm⟩ := h d
    exact ⟨m + 1, hm.trans (alphaPlus_towerID_lt_succ m)⟩

end RichBandEquivalences

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

private abbrev nω : ONote := ONote.omega
private abbrev n1 : ONote := ONote.ofNat 1
private abbrev n2 : ONote := ONote.ofNat 2
private abbrev nω2 : ONote := ONote.opow nω n2
private abbrev nωPowω : ONote := ONote.opow nω nω
private abbrev nωPowω2 : ONote := ONote.opow nω nω2

theorem r1calc_endpoint_omegaPowOmegaSq :
    R1Calculator.endpoint nωPowω2 = ONote.add (ONote.add nωPowω2 nω2) n2 := by
  decide

theorem r1calc_interval_omegaPowOmegaSq_at_wall :
    R1Calculator.intervalCheck ⟨nωPowω2, by decide⟩
      ⟨ONote.add (ONote.add nωPowω2 nω2) n2, by decide⟩ = true := by
  decide

theorem r1calc_interval_omegaPowOmegaSq_past_wall :
    R1Calculator.intervalCheck ⟨nωPowω2, by decide⟩
      ⟨ONote.add (ONote.add nωPowω2 nω2) (ONote.ofNat 3), by decide⟩ = false := by
  decide

theorem r1calc_endpoint_omegaPowOmegaMul2 :
    R1Calculator.endpoint (ONote.opow nω (ONote.mul nω n2)) =
      ONote.add (ONote.add (ONote.opow nω (ONote.mul nω n2)) (ONote.mul nω n2)) n1 := by
  decide

theorem r1calc_interval_omegaPowOmegaMul2_at_wall :
    R1Calculator.intervalCheck ⟨ONote.opow nω (ONote.mul nω n2), by decide⟩
      ⟨ONote.add (ONote.add (ONote.opow nω (ONote.mul nω n2)) (ONote.mul nω n2)) n1, by decide⟩ = true := by
  decide

end R1CalculatorChecks

#print axioms alphaPlus_towerID_zero_eq_nextEps
#print axioms alphaPlus_towerID_zero_eq_eps1
#print axioms alphaPlus_towerID_succ_nextEps_closed
#print axioms nextEps_lt_alphaPlus_towerID_succ
#print axioms nextEps_towerID_succ_mul_lt_alphaPlus
#print axioms towerID_succ_nextEps_closed
#print axioms theta_baseΩ_one_zero_eq_opow
#print axioms thetaSup_baseΩ_one_zero_eq_nextEps
#print axioms nest_baseΩ_one_zero_eq_nextEps
#print axioms muTowerReference_one_one
#print axioms muTowerReference_one_two
#print axioms muTowerReference_tail_nextEps
#print axioms eval_muTowerReference_one_two_in_BHO_band
#print axioms chainValue_three_lt_alphaPlus_towerID_succ_iff
#print axioms chainValue_three_lt_towerID_succ_iff
#print axioms chainValue_three_in_BHO_band_of_le_BHO
#print axioms chainValue_three_in_exact_BHO_band_of_eq_BHO
#print axioms rich_oneInf_iff_forall_exists_alphaPlus
#print axioms rich_oneInf_iff_forall_exists_nextEps_towerID
#print axioms rich_oneInf_iff_forall_exists_alphaPlus_kappaRoot
#print axioms r1calc_endpoint_omegaPowOmegaSq
#print axioms r1calc_interval_omegaPowOmegaSq_at_wall
#print axioms r1calc_interval_omegaPowOmegaSq_past_wall
#print axioms r1calc_endpoint_omegaPowOmegaMul2
#print axioms r1calc_interval_omegaPowOmegaMul2_at_wall

end LogicUnity.CrossRepo.HeightRichAlphaPlusBands
