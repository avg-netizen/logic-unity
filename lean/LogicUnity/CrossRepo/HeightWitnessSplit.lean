import LogicUnity.CrossRepo.RoadmapHeight
import LogicUnity.CrossRepo.Wilken2021R2Bridge
import LogicUnity.CrossRepo.RnLimitAtoms
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import R1Calculator

/-!
# HEIGHT: Witness-Family Split Criteria, First Wilken Level Calibration (`θ¹₀ = ε₀`),
and Native Pure-`R₂` Row Claims

Advances `ROADMAP.md` active target **HEIGHT** (`coreBound = Wilken2021.oneInf stdΩ` via
`RoadmapHeight.internal_test`):

1. **General `RoadmapHeight` witness-family criteria** (for any `presents (· ≤ 2) false R`
   and any `L : Ord`):
   - `min1_of_openWall`: `OpenWall R X → Min1 (R 1) X`.
   - `min1_succ_of_hardWall`: `HardWall R H → Min1 (R 1) (H + 1)`.
   - `stops_of_cofinal_min1`, `stops_of_cofinal_openWall`, `stops_of_cofinal_hardWall`:
     cofinal `≤₁`-minimal points, open walls, or hard walls below `L` yield `Stops R L`.
   - `stops_of_cofinal_stops`: a cofinal family of ordinals `< L` each satisfying `Stops`
     yields `Stops R L`.
   - `stops_of_iSup_openWall`: if `f : ℕ → Ord` is strictly increasing and each
     `f n` is an `OpenWall`, then `Stops R (⨆ n, f n)`.
   - `le_coreBound_of_cofinal_min1`, `le_coreBound_of_cofinal_openWall`,
     `le_coreBound_of_cofinal_hardWall`: immediate upper-bound corollaries via `stops_upper`.
   - `coreBound_eq_of_rich_and_min1`, `coreBound_eq_of_rich_and_openWall`,
     `coreBound_eq_of_rich_and_hardWall`: full `coreBound = L` criteria from `internal_test`.

2. **Exact calibration of Wilken's first tower level at `τ = 1` (`stdΩ`)**:
   - `omegaTower_lt_eps0`, `iSup_omegaTower_eq_eps0`: `(ω ^ ·)^[k] 0` is strictly increasing
     with supremum `ε_ 0`.
   - `eps0_lt_std_Omega_one`: `ε_ 0 < stdΩ 1` (`= ω₁`), via `stdLadder.iSup_nat_lt`.
   - `theta_std_one_zero_eq_opow`: for every `η < ε_ 0`, `theta stdΩ 1 0 η = ω ^ η`
     (proved directly from `theta_eq_step` and `theta_le_of_candidate`, no extra axioms).
   - `bigTheta_std_one_zero_eq_tower`: `bigTheta stdΩ 1 k 0 = omegaTower k`.
   - `thetaSup_std_one_zero_eq_eps0`: `thetaSup stdΩ 1 0 = ε_ 0`.
   - `eps0_le_oneInf_std`: `ε_ 0 ≤ oneInf stdΩ`.
   - `eps0_lt_oneInf_std`: `ε_ 0 < oneInf stdΩ` (witnessed at level `n = 2`).

3. **Native pure-`R₂` row claims on the witness family `{ε_ N | N < ω}` and `ε_ ω`**:
   - `stops_eps_omega`: `RoadmapHeight.Stops R (ε_ ω)` unconditionally via
     `RnLimitAtoms.openWall_eps_nat`.
   - `eps_omega_le_coreBound`: `ε_ ω ≤ coreBound` via `RoadmapHeight.stops_upper`.
   - `thetaSup_std_one_zero_lt_coreBound`: `thetaSup stdΩ 1 0 < coreBound`.
   - `native_pair_below_eps_omega`: every `N : ℕ` yields a proper `<₂`-pair
     `ε_ N * ω <₂ ε_ N * (ω + 1)` strictly below `ε_ ω`.
   - `smallVeblenOrdinal_le_coreBound`: unconditional lower bound from `RnSmallVeblenOrdinal`.

4. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`:
   `1`, `ω`, `ω ^ 2`, `ω ^ ω`.
-/

namespace LogicUnity.CrossRepo.HeightWitnessSplit

open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff stops_upper internal_test)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows2_rows1)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.Wilken2021
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. General `RoadmapHeight` witness-family split criteria -/

section SplitCriteria

variable {R : Rows} (hR : presents (· ≤ 2) false R) {L : O}

theorem min1_of_openWall {X : O} (hX : OpenWall R X) : Min1 (R 1) X :=
  fun u hu => hX u hu X le_rfl

theorem min1_succ_of_hardWall {H : O} (hH : HardWall R H) : Min1 (R 1) (H + 1) :=
  fun u hu => hH u (Order.lt_add_one_iff.1 hu) (H + 1) (lt_add_one H)

theorem stops_of_cofinal_min1
    (h : ∀ x < L, ∃ κ, x < κ ∧ κ < L ∧ Min1 (R 1) κ) : Stops R L := by
  intro x hx
  obtain ⟨κ, hxκ, hκL, hmin⟩ := h x hx
  exact ⟨κ, hxκ, hκL, hmin x hxκ⟩

theorem stops_of_cofinal_openWall
    (h : ∀ x < L, ∃ X, x < X ∧ X < L ∧ OpenWall R X) : Stops R L :=
  stops_of_cofinal_min1 fun x hx =>
    let ⟨X, hxX, hXL, hO⟩ := h x hx
    ⟨X, hxX, hXL, min1_of_openWall hO⟩

theorem stops_of_cofinal_hardWall
    (h : ∀ x < L, ∃ H, x ≤ H ∧ H + 1 < L ∧ HardWall R H) : Stops R L :=
  stops_of_cofinal_min1 fun x hx =>
    let ⟨H, hxH, hHL, hHW⟩ := h x hx
    ⟨H + 1, hxH.trans_lt (lt_add_one H), hHL, min1_succ_of_hardWall hHW⟩

theorem stops_of_cofinal_stops {ι : Type*} (f : ι → O)
    (hlt : ∀ i, f i < L)
    (hcof : ∀ x < L, ∃ i, x < f i)
    (hS : ∀ i, Stops R (f i)) : Stops R L := by
  intro x hx
  obtain ⟨i, hxi⟩ := hcof x hx
  obtain ⟨y, hxy, hyf, hnr⟩ := hS i x hxi
  exact ⟨y, hxy, hyf.trans (hlt i), hnr⟩

theorem stops_of_iSup_openWall (f : ℕ → O)
    (hstrict : StrictMono f)
    (hopen : ∀ n, OpenWall R (f n)) : Stops R (⨆ n, f n) := by
  apply stops_of_cofinal_openWall
  intro x hx
  have hex : ∃ n, x < f n := by
    by_contra hno
    push Not at hno
    exact hx.not_ge (Ordinal.iSup_le hno)
  obtain ⟨n, hxn⟩ := hex
  refine ⟨f n, hxn, ?_, hopen n⟩
  exact (hstrict (Nat.lt_succ_self n)).trans_le
    (Ordinal.le_iSup (f := f) (n + 1))

include hR

theorem le_coreBound_of_cofinal_min1
    (h : ∀ x < L, ∃ κ, x < κ ∧ κ < L ∧ Min1 (R 1) κ) : L ≤ coreBound :=
  stops_upper hR L (stops_of_cofinal_min1 h)

theorem le_coreBound_of_cofinal_openWall
    (h : ∀ x < L, ∃ X, x < X ∧ X < L ∧ OpenWall R X) : L ≤ coreBound :=
  stops_upper hR L (stops_of_cofinal_openWall h)

theorem le_coreBound_of_cofinal_hardWall
    (h : ∀ x < L, ∃ H, x ≤ H ∧ H + 1 < L ∧ HardWall R H) : L ≤ coreBound :=
  stops_upper hR L (stops_of_cofinal_hardWall h)

theorem coreBound_eq_of_rich_and_min1 (hr : Rich R L)
    (hs : ∀ x < L, ∃ κ, x < κ ∧ κ < L ∧ Min1 (R 1) κ) : coreBound = L :=
  (internal_test hR L).2 ⟨hr, stops_of_cofinal_min1 hs⟩

theorem coreBound_eq_of_rich_and_openWall (hr : Rich R L)
    (hs : ∀ x < L, ∃ X, x < X ∧ X < L ∧ OpenWall R X) : coreBound = L :=
  (internal_test hR L).2 ⟨hr, stops_of_cofinal_openWall hs⟩

theorem coreBound_eq_of_rich_and_hardWall (hr : Rich R L)
    (hs : ∀ x < L, ∃ H, x ≤ H ∧ H + 1 < L ∧ HardWall R H) : coreBound = L :=
  (internal_test hR L).2 ⟨hr, stops_of_cofinal_hardWall hs⟩

end SplitCriteria

/-! ### 2. Exact calibration of Wilken's first tower level: `thetaSup stdΩ 1 0 = ε_ 0` -/

section FirstWilkenLevel

/-- The omega-tower `(ω ^ ·)^[k] 0`. -/
noncomputable def omegaTower (k : ℕ) : O := (fun x : O => ω ^ x)^[k] 0

theorem omegaTower_zero : omegaTower 0 = 0 := rfl
theorem omegaTower_succ (k : ℕ) : omegaTower (k + 1) = ω ^ omegaTower k :=
  Function.iterate_succ_apply' _ k 0

theorem omegaTower_lt_succ (k : ℕ) : omegaTower k < omegaTower (k + 1) := by
  induction k with
  | zero => simp [omegaTower_zero, omegaTower_succ]
  | succ k ih =>
    rw [omegaTower_succ (k + 1), omegaTower_succ k]
    rw [omegaTower_succ k] at ih
    exact (opow_lt_opow_iff_right one_lt_omega0).2 ih

theorem omegaTower_strictMono : StrictMono omegaTower :=
  strictMono_nat_of_lt_succ omegaTower_lt_succ

theorem omegaTower_lt_eps0 (k : ℕ) : omegaTower k < ε_ 0 := by
  induction k with
  | zero => exact Ordinal.epsilon_pos 0
  | succ k ih =>
    rw [omegaTower_succ, ← omega0_opow_epsilon 0]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 ih

theorem iSup_omegaTower_eq_eps0 : (⨆ k : ℕ, omegaTower k) = ε_ 0 := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun k => (omegaTower_lt_eps0 k).le
  · have hfix : ω ^ (⨆ k : ℕ, omegaTower k) ≤ ⨆ k : ℕ, omegaTower k := by
      have hbdd : BddAbove (Set.range omegaTower) :=
        ⟨ε_ 0, by rintro _ ⟨k, rfl⟩; exact (omegaTower_lt_eps0 k).le⟩
      rw [(isNormal_opow one_lt_omega0).map_iSup hbdd]
      refine Ordinal.iSup_le fun k => ?_
      rw [← omegaTower_succ]
      exact Ordinal.le_iSup omegaTower (k + 1)
    exact epsilon_zero_le_of_omega0_opow_le hfix

theorem eps0_lt_std_Omega_one : ε_ 0 < stdΩ 1 := by
  rw [← iSup_omegaTower_eq_eps0]
  refine stdLadder.iSup_nat_lt fun k => ?_
  induction k with
  | zero => simpa [omegaTower_zero] using stdLadder.pos 1
  | succ k ih =>
    rw [omegaTower_succ]
    have hω : (ω : O) < stdΩ 1 := by
      rw [← stdLadder.card_ord 0, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]
      exact stdLadder.aleph0_lt 0
    have := isPrincipal_opow_ord (stdLadder.regular 0).aleph0_le
      (by rw [stdLadder.card_ord 0]; exact hω)
      (by rw [stdLadder.card_ord 0]; exact ih)
    simpa [stdLadder.card_ord 0] using this

/-- For `η < ε_ 0`, `theta stdΩ 1 0 η = ω ^ η` (Wilken's first level at `τ = 1`). -/
theorem theta_std_one_zero_eq_opow : ∀ η : O, η < ε_ 0 → theta stdΩ 1 0 η = ω ^ η := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η IH =>
    intro hη
    have hltη : η < stdΩ 1 := hη.trans eps0_lt_std_Omega_one
    have hltθ : theta stdΩ 1 0 η < stdΩ 1 := theta_lt_of_lt Nat.zero_lt_one stdLadder hltη
    have hP : IsPrincipal (· + ·) (ω ^ η) := isPrincipal_add_omega0_opow η
    apply le_antisymm
    · -- `ω ^ η` is a candidate for `theta stdΩ 1 0 η`
      have hηlt : η < ω ^ η := by
        by_contra! hle
        exact hη.not_ge (epsilon_zero_le_of_omega0_opow_le hle)
      have hpowΩ : ω ^ η < stdΩ 1 := by
        have : ω ^ η < ε_ 0 := by
          rw [← omega0_opow_epsilon 0]
          exact (opow_lt_opow_iff_right one_lt_omega0).2 hη
        exact this.trans eps0_lt_std_Omega_one
      refine theta_le_of_candidate Nat.zero_lt_one ⟨hpowΩ, ?_, Hull.lowβ hηlt⟩
      intro x hx hxΩ
      have key : ∀ y, C stdΩ 1 0 η (ω ^ η) y → y < ω ^ η ∨ stdΩ 1 ≤ y := by
        intro y hy
        induction hy with
        | lowΩ h =>
          rw [stdΩ_zero] at h
          exact Or.inl (h.trans_le (Order.one_le_iff_ne_zero.2 (opow_pos _ omega0_pos).ne'))
        | lowβ h => exact Or.inl h
        | @add a b _ _ ih₁ ih₂ =>
          rcases ih₁ with h₁ | h₁
          · rcases ih₂ with h₂ | h₂
            · exact Or.inl (hP h₁ h₂)
            · exact Or.inr (le_add_left h₂)
          · exact Or.inr (le_add_right h₁)
        | high hk hkn _ _ _ => omega
        | @self ξ h _ _ =>
          rw [IH ξ h (h.trans hη)]
          exact Or.inl ((opow_lt_opow_iff_right one_lt_omega0).2 h)
      exact (key x hx).resolve_right (not_le.2 hxΩ)
    · -- `ω ^ η ≤ theta stdΩ 1 0 η` by minimality of `ω ^ η`
      have hpos : 0 < theta stdΩ 1 0 η :=
        (show (0 : O) < 1 from zero_lt_one).trans_le (Omega_le_theta Nat.zero_lt_one stdLadder)
      obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1
        (theta_principal Nat.zero_lt_one stdLadder)).resolve_left hpos.ne'
      have he' : ω ^ e = theta stdΩ 1 0 η := he
      rw [← he']
      refine (opow_le_opow_iff_right one_lt_omega0).2 ?_
      have hη_lt_θ : η < theta stdΩ 1 0 η := lt_theta Nat.zero_lt_one stdLadder hltη
      by_contra! he_lt_η
      have hlt_pow : ω ^ e < theta stdΩ 1 0 η := by
        rw [← IH e he_lt_η (he_lt_η.trans hη)]
        exact theta_lt_theta Nat.zero_lt_one he_lt_η hltθ
          (Hull.lowβ (he_lt_η.trans hη_lt_θ))
          (theta_lt_of_lt Nat.zero_lt_one stdLadder (he_lt_η.trans hltη))
      exact hlt_pow.ne he'

theorem bigTheta_std_one_zero_eq_tower (k : ℕ) : bigTheta stdΩ 1 k 0 = omegaTower k := by
  rw [bigTheta_top (by omega)]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, omegaTower_succ]
    exact theta_std_one_zero_eq_opow (omegaTower k) (omegaTower_lt_eps0 k)

/-- Wilken 2021's first tower level at `τ = 1` is exactly `ε₀`. -/
theorem thetaSup_std_one_zero_eq_eps0 : thetaSup stdΩ 1 0 = ε_ 0 := by
  unfold thetaSup
  simp_rw [bigTheta_std_one_zero_eq_tower]
  exact iSup_omegaTower_eq_eps0

theorem eps0_le_oneInf_std : ε_ 0 ≤ oneInf stdΩ := by
  rw [← thetaSup_std_one_zero_eq_eps0]
  exact Ordinal.le_iSup (fun n => thetaSup stdΩ (n + 1) 0) 0

/-- `ε_ 0 < oneInf stdΩ`, witnessed at level `n = 2` (`thetaSup stdΩ 2 0`). -/
theorem eps0_lt_oneInf_std : ε_ 0 < oneInf stdΩ := by
  have h1_lt_2 : stdΩ 1 < theta stdΩ 2 1 (stdΩ 1) :=
    lt_theta (by decide : 1 < 2) stdLadder (stdLadder.lt_succ 1)
  have h1_val : bigTheta stdΩ 2 1 0 = theta stdΩ 2 0 (stdΩ 1) := by
    rw [bigTheta_of_lt (by decide : 0 + 1 < 2),
        bigTheta_top (by decide : ¬ 1 + 1 < 2)]
    simp only [Function.iterate_one]
    rw [theta_zero (by decide : 1 < 2) stdLadder]
  have hθ1_lt : theta stdΩ 2 0 (stdΩ 1) < stdΩ 1 := by
    have h1 := (bigTheta_collapse stdLadder (n := 2) (j := 0) (by decide : 0 < 2) 1).1
    rwa [h1_val] at h1
  have h2_val : bigTheta stdΩ 2 2 0 = theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1)) := by
    rw [bigTheta_of_lt (by decide : 0 + 1 < 2),
        bigTheta_top (by decide : ¬ 1 + 1 < 2)]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [theta_zero (by decide : 1 < 2) stdLadder]
  have hhi_lt : theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1)) < stdΩ 1 := by
    have h1 := (bigTheta_collapse stdLadder (n := 2) (j := 0) (by decide : 0 < 2) 2).1
    rwa [h2_val] at h1
  -- Every `omegaTower k` is strictly below `theta stdΩ 2 0 (stdΩ 1)`
  have htower_lt : ∀ k : ℕ, omegaTower k < theta stdΩ 2 0 (stdΩ 1) := by
    intro k
    induction k with
    | zero =>
      exact (show (0 : O) < 1 from zero_lt_one).trans_le
        (Omega_le_theta (by decide : 0 < 2) stdLadder)
    | succ k ih =>
      rw [omegaTower_succ]
      have hlt_k : omegaTower k < stdΩ 1 :=
        (omegaTower_lt_eps0 k).trans eps0_lt_std_Omega_one
      have hθk_lt : theta stdΩ 2 0 (omegaTower k) < theta stdΩ 2 0 (stdΩ 1) :=
        theta_lt_theta (by decide : 0 < 2) hlt_k hθ1_lt (Hull.lowβ ih)
          (theta_lt_of_lt (by decide : 0 < 2) stdLadder hlt_k)
      -- Moreover `ω ^ η ≤ theta stdΩ 2 0 η` for every `η < ε_ 0`
      have hle_opow : ∀ η : O, η < ε_ 0 → ω ^ η ≤ theta stdΩ 2 0 η := by
        intro η
        induction η using WellFoundedLT.induction with
        | ind η IH2 =>
          intro hη
          have hltη : η < stdΩ 1 := hη.trans eps0_lt_std_Omega_one
          have hθ_lt : theta stdΩ 2 0 η < stdΩ 1 :=
            theta_lt_of_lt (by decide : 0 < 2) stdLadder hltη
          have hη_lt_θ : η < theta stdΩ 2 0 η :=
            lt_theta (by decide : 0 < 2) stdLadder hltη
          have hp : 0 < theta stdΩ 2 0 η :=
            (show (0 : O) < 1 from zero_lt_one).trans_le
              (Omega_le_theta (by decide : 0 < 2) stdLadder)
          obtain ⟨e', he'⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1
            (theta_principal (by decide : 0 < 2) stdLadder)).resolve_left hp.ne'
          rw [← he']
          refine (opow_le_opow_iff_right one_lt_omega0).2 ?_
          by_contra! he'_lt
          have h1 : theta stdΩ 2 0 e' < theta stdΩ 2 0 η :=
            theta_lt_theta (by decide : 0 < 2) he'_lt hθ_lt
              (Hull.lowβ (he'_lt.trans hη_lt_θ))
              (theta_lt_of_lt (by decide : 0 < 2) stdLadder (he'_lt.trans hltη))
          have h2 : ω ^ e' ≤ theta stdΩ 2 0 e' := IH2 e' he'_lt (he'_lt.trans hη)
          exact (h2.trans_lt h1).ne he'
      exact (hle_opow (omegaTower k) (omegaTower_lt_eps0 k)).trans_lt hθk_lt
  have hle_eps : ε_ 0 ≤ theta stdΩ 2 0 (stdΩ 1) := by
    rw [← iSup_omegaTower_eq_eps0]
    exact Ordinal.iSup_le fun k => (htower_lt k).le
  have hlt12 : theta stdΩ 2 0 (stdΩ 1) < theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1)) := by
    have hmem : C stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1))
        (theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1))) (stdΩ 1) := by
      have h0 : theta stdΩ 2 1 0 = stdΩ 1 := theta_zero (by decide : 1 < 2) stdLadder
      have hlow : C stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1))
          (theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1))) 0 :=
        Hull.lowΩ (stdLadder.pos 0)
      have hhi := Hull.high (m := 0) (k := 1) (n := 2) (by decide : 0 < 1) (by decide : 1 < 2)
        (stdLadder.pos (1 + 2)) hlow
      rwa [h0] at hhi
    exact theta_lt_theta (by decide : 0 < 2) h1_lt_2 hhi_lt hmem hθ1_lt
  have hsup2 : theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1)) ≤ thetaSup stdΩ 2 0 := by
    rw [← h2_val]
    exact Ordinal.le_iSup (fun k => bigTheta stdΩ 2 k 0) 2
  exact (hle_eps.trans_lt hlt12).trans_le
    (hsup2.trans (Ordinal.le_iSup (fun n => thetaSup stdΩ (n + 1) 0) 1))

end FirstWilkenLevel

/-! ### 3. Native pure-`R₂` row claims on the `HEIGHT` witness families -/

section NativeRowClaims

variable {R : Rows}

theorem eps_lt_eps {a b : O} (h : a < b) : ε_ a < ε_ b := by
  rw [epsilon_eq_deriv, epsilon_eq_deriv]
  exact (isNormal_deriv (fun x => ω ^ x)).strictMono h

/-- `ε_ ω` satisfies `RoadmapHeight.Stops` unconditionally in pure `R₂`,
witnessed by the open-wall family `{ε_ N | N < ω}` from `RnLimitAtoms`. -/
theorem stops_eps_omega (hR : presents (· ≤ 2) false R) : Stops R (ε_ ω) := by
  apply stops_of_cofinal_openWall
  intro x hx
  obtain ⟨N, hN⟩ := RnLimitAtoms.lt_eps_omega_iff hx
  refine ⟨ε_ ((N + 1 : ℕ) : O), hN, ?_, RnLimitAtoms.openWall_eps_nat hR N⟩
  exact eps_lt_eps (natCast_lt_omega0 (N + 1))

/-- `ε_ ω ≤ coreBound` via `RoadmapHeight.stops_upper`. -/
theorem eps_omega_le_coreBound (hR : presents (· ≤ 2) false R) : ε_ ω ≤ coreBound :=
  stops_upper hR (ε_ ω) (stops_eps_omega hR)

/-- Wilken's first tower level `θ¹₀ = ε_ 0` lies strictly below `coreBound`. -/
theorem thetaSup_std_one_zero_lt_coreBound (hR : presents (· ≤ 2) false R) :
    thetaSup stdΩ 1 0 < coreBound := by
  rw [thetaSup_std_one_zero_eq_eps0]
  have hlt : ε_ (0 : O) < ε_ ω := eps_lt_eps omega0_pos
  exact hlt.trans_le (eps_omega_le_coreBound hR)

/-- Every `ε_ N` (`N : ℕ`) yields a proper `<₂`-pair strictly below `ε_ ω`. -/
theorem native_pair_below_eps_omega (hR : presents (· ≤ 2) false R) (N : ℕ) :
    ε_ (N : O) * ω < ε_ ω ∧ ε_ (N : O) * (ω + 1) < ε_ ω ∧
    R 2 (ε_ (N : O) * ω) (ε_ (N : O) * (ω + 1)) := by
  have h1 : ε_ (N : O) * ω < ε_ ω := by
    simpa [opow_one] using RnLimitAtoms.eps_nat_mul_omega_lt_eps_omega N
  have h2 : ε_ (N : O) * (ω + 1) < ε_ ω := by
    rw [mul_add_one]
    have hε : ε_ (N : O) < ε_ ω := eps_lt_eps (natCast_lt_omega0 N)
    have hP : IsPrincipal (· + ·) (ε_ ω) := by
      rw [← omega0_opow_epsilon ω]
      exact isPrincipal_add_omega0_opow (ε_ ω)
    exact hP h1 hε
  exact ⟨h1, h2, RnLimitAtoms.pair_eps_nat hR N⟩

/-- Unconditional lower bound from `RnSmallVeblenOrdinal`: `smallVeblenOrdinal ≤ coreBound`. -/
theorem smallVeblenOrdinal_le_coreBound :
    Lanes.AstraA6.smallVeblenOrdinal ≤ coreBound :=
  RnSmallVeblenOrdinal.smallVeblenOrdinal_le_unmarkedOrderType.trans
    (RnUnmarkedCore313.unmarkedOrderType_le_coreBound)

end NativeRowClaims

/-! ### 4. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩

theorem r1calc_endpoint_one : endpoint nOne.val = nOne.val := by decide
theorem r1calc_endpoint_omega : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_interval_omega_omegaPlus1 :
    intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_endpoint_omega_sq :
    endpoint nOmegaSq.val = .oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero) := by decide
theorem r1calc_endpoint_omega_pow_omega :
    endpoint nOmegaPowOmega.val = .oadd nOmega.val 1 nOmegaPlus1.val := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightWitnessSplit

#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.stops_of_cofinal_min1
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.stops_of_cofinal_openWall
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.stops_of_cofinal_hardWall
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.stops_of_iSup_openWall
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.coreBound_eq_of_rich_and_min1
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.theta_std_one_zero_eq_opow
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.bigTheta_std_one_zero_eq_tower
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.thetaSup_std_one_zero_eq_eps0
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.eps0_lt_oneInf_std
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.stops_eps_omega
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.eps_omega_le_coreBound
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.thetaSup_std_one_zero_lt_coreBound
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.native_pair_below_eps_omega
#print axioms LogicUnity.CrossRepo.HeightWitnessSplit.smallVeblenOrdinal_le_coreBound
