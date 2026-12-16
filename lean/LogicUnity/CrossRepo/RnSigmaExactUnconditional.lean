import LogicUnity.CrossRepo.RnRootsEps
import LogicUnity.CrossRepo.RnNuExact
import LogicUnity.CrossRepo.RnIndexOmegaOmega

/-!
# Unconditional Exact Calibration `σ = ε_(ω^ω)`, `ν = ε_(ω^ω)·(ω+1)+ω+1`, `B(n) = ε_(ω^n)·(ω+1)+n`,
and `ι(ν) = ε_(ω^ω)` in Pure `R₂`

Setting: `presents (· ≤ 2) false rows` alone (no extra axioms, no Wilken collapsing oracle).

This module discharges all upper witnesses `(U_n)` (`n ≥ 1`) of A-R1082/A-R1087 unconditionally
via well-founded induction over all ordinals `α < ω^ω`:
1. `OpenWall rows (ε_ α)` (`α > 0`), `Roots rows (ε_ α)`, `rows 2 (ε_ α * ω) (ε_ α * (ω + 1))`,
2. `rows 1 (ε_ α * ω) (ε_ α * (ω + 1) + m)` whenever `α > 0` and `ω ^ m ∣ α` (proved by a
   general `+(j+1)` row-1 finite-diagram copy-reflection theorem `limit_reach_plus`),
3. `RnSigmaOmegaOmega.Pat rows L (ε_ α * ω) (ε_ α * (ω + 1) + m)` for every `L` with `idx L = α`.

Consequences (all unconditional in pure `R₂`):
* `sigma_eq_eps_omega_omega`: `RnLimitIterationCode.iterationSup = ε_ (ω ^ ω)`
* `nu_eq_eps_omega_omega`: `RnNu.sOmegaValue = ε_ (ω ^ ω) * (ω + 1) + ω + 1`
* `exact_B_value`: `RnLimitRowCode.value n = ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)` (`n ≥ 1`)
* `exact_B_index`: `valueIndex (B n) = ε_ (ω ^ (n : Ord))` and `κ_(ε_(ω^n)) = ε_(ω^n)` (`n ≥ 1`)
* `encoder_src1_eq_B1`: `encoder 2 src1 _ = B 1`
* `exact_nu_index`: `valueIndex ν = ε_ (ω ^ ω)` and `κ_(ε_(ω^ω)) = ε_(ω^ω)`
-/

namespace LogicUnity.CrossRepo.RnSigmaExactUnconditional

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open LogicUnity.CrossRepo.RnRootsEps
open LogicUnity.CrossRepo.RnFirstPairWitness (push sigma_two)
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. `RnSigmaOmegaOmega` shift/monotonicity, `Σ₂` reach-and-avoid, and helper laws -/

theorem pat_shift {X Y β : Ord} (hI : IsoBelow rows X Y β) :
    ∀ (L : List ℕ) (a c : Ord), a ≤ c → c < β →
      RnSigmaOmegaOmega.Pat rows L (Y + a) (Y + c) →
      RnSigmaOmegaOmega.Pat rows L (X + a) (X + c)
  | [], a, c, hac, hc, ⟨⟨b, ⟨hcb, h2⟩, hbe⟩, h1⟩ => by
      have hYb : Y ≤ b := le_self_add.trans hcb.le
      have eb := offset_eq hYb
      have h1' : a < b - Y := by rw [← eb] at hcb; exact (add_lt_add_iff_left Y).1 hcb
      have h2' : b - Y ≤ c := by rw [← eb] at hbe; exact (add_le_add_iff_left Y).1 hbe
      rw [← eb] at h2
      refine ⟨⟨X + (b - Y), ⟨(add_lt_add_iff_left X).2 h1',
        (hI.row (Or.inr rfl) h1'.le (h2'.trans_lt hc)).2 h2⟩,
        (add_le_add_iff_left X).2 h2'⟩,
        (hI.row (Or.inl rfl) hac hc).2 h1⟩
  | m :: L, a, c, hac, hc, ⟨⟨b, ⟨⟨e', ⟨c', hcc', hP⟩, he'b⟩, h2⟩, hbm⟩, h1⟩ => by
      have hYc' : Y ≤ c' := le_self_add.trans hcc'.le
      have hYe' : Y ≤ e' := hYc'.trans hP.lt.le
      have hYb : Y ≤ b := hYe'.trans he'b.le
      have ec' := offset_eq hYc'
      have ee' := offset_eq hYe'
      have eb := offset_eq hYb
      have ha_c' : a < c' - Y := by rw [← ec'] at hcc'; exact (add_lt_add_iff_left Y).1 hcc'
      have hc'_e' : c' - Y ≤ e' - Y := sub_mono hYe' hP.lt.le
      have he'_b : e' - Y < b - Y := by rw [← ee', ← eb] at he'b; exact (add_lt_add_iff_left Y).1 he'b
      have hb_c : b - Y + (m : Ord) ≤ c := by
        rw [← eb, add_assoc] at hbm; exact (add_le_add_iff_left Y).1 hbm
      have hbc : b - Y ≤ c := le_self_add.trans hb_c
      have hab : a ≤ b - Y := (ha_c'.le.trans hc'_e').trans he'_b.le
      rw [← ec', ← ee'] at hP
      rw [← eb] at h2
      refine ⟨⟨X + (b - Y), ⟨⟨X + (e' - Y), ⟨X + (c' - Y), (add_lt_add_iff_left X).2 ha_c',
        pat_shift hI L _ _ hc'_e' (lt_of_lt_of_le he'_b hbc |>.trans hc) hP⟩,
        (add_lt_add_iff_left X).2 he'_b⟩,
        (hI.row (Or.inr rfl) hab (hbc.trans_lt hc)).2 h2⟩, ?_⟩,
        (hI.row (Or.inl rfl) hac hc).2 h1⟩
      rw [add_assoc]
      exact (add_le_add_iff_left X).2 hb_c

theorem covS_mono : ∀ (t : RnSigmaOmegaOmega.Tm) {u u' y y' : Ord},
    RnSigmaOmegaOmega.Cov rows t u y → u' ≤ u → y ≤ y' →
    RnSigmaOmegaOmega.Cov rows t u' y'
  | .nil, _, _, _, _, h, hu, hy => hu.trans (h.trans hy)
  | .wrap _ r, _, _, _, _, ⟨z, ⟨x, hux, hCa, hx⟩, hCr⟩, hu, hy =>
      ⟨z, ⟨x, hu.trans_lt hux, hCa, hx⟩, covS_mono r hCr le_rfl hy⟩
  | .gen _ r, _, _, _, _, ⟨e, ⟨c, huc, hP⟩, hCr⟩, hu, hy =>
      ⟨e, ⟨c, hu.trans_lt huc, hP⟩, covS_mono r hCr le_rfl hy⟩

theorem covS_shift {X Y β : Ord} (hI : IsoBelow rows X Y β) :
    ∀ (t : RnSigmaOmegaOmega.Tm) (a c : Ord), a ≤ c → c < β →
      RnSigmaOmegaOmega.Cov rows t (Y + a) (Y + c) →
      RnSigmaOmegaOmega.Cov rows t (X + a) (X + c)
  | .nil, _, _, hac, _, _ => (add_le_add_iff_left X).2 hac
  | .wrap s r, a, c, _, hc, ⟨z, ⟨x, hux, hCa, hx⟩, hCr⟩ => by
      have hYx : Y ≤ x := le_self_add.trans hux.le
      have hxz : x ≤ z := hCa.le
      have hYz : Y ≤ z := hYx.trans hxz
      have hzc : z ≤ Y + c := hCr.le
      have e1 := offset_eq hYx
      have e2 := offset_eq hYz
      have h1 : a < x - Y := by rw [← e1] at hux; exact (add_lt_add_iff_left Y).1 hux
      have h2 : x - Y ≤ z - Y := sub_mono hYz hxz
      have h3 : z - Y ≤ c := by rw [← e2] at hzc; exact (add_le_add_iff_left Y).1 hzc
      rw [← e1, ← e2] at hCa hx
      rw [← e2] at hCr
      exact ⟨X + (z - Y), ⟨X + (x - Y), (add_lt_add_iff_left X).2 h1,
        covS_shift hI s _ _ h2 (h3.trans_lt hc) hCa,
        (hI.row (Or.inl rfl) h2 (h3.trans_lt hc)).2 hx⟩, covS_shift hI r _ _ h3 hc hCr⟩
  | .gen L r, a, c, _, hc, ⟨e, ⟨c₀, huc, hP⟩, hCr⟩ => by
      have hYc : Y ≤ c₀ := le_self_add.trans huc.le
      have hce : c₀ ≤ e := hP.lt.le
      have hYe : Y ≤ e := hYc.trans hce
      have hec : e ≤ Y + c := hCr.le
      have e1 := offset_eq hYc
      have e2 := offset_eq hYe
      have h1 : a < c₀ - Y := by rw [← e1] at huc; exact (add_lt_add_iff_left Y).1 huc
      have h2 : c₀ - Y ≤ e - Y := sub_mono hYe hce
      have h3 : e - Y ≤ c := by rw [← e2] at hec; exact (add_le_add_iff_left Y).1 hec
      rw [← e1, ← e2] at hP
      rw [← e2] at hCr
      exact ⟨X + (e - Y), ⟨X + (c₀ - Y), (add_lt_add_iff_left X).2 h1,
        pat_shift hI L _ _ h2 (h3.trans_lt hc) hP⟩, covS_shift hI r _ _ h3 hc hCr⟩

/-- Generalized `tower_le_of_reach` for `RnSigmaOmegaOmega.Tm` below any `ε_(ω^m)` (`m ≥ 1`). -/
theorem tower_le_of_reach_gen (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m)
    {X u y₀ : Ord} {t₀ : RnSigmaOmegaOmega.Tm}
    (hXap : IsPrincipal (· + ·) X) (hPX : P < X)
    (hu : u < X) (hlev : u < ε_ (ω ^ (m : Ord))) (huX : rows 1 u X)
    (hC : RnSigmaOmegaOmega.Cov rows t₀ 1 y₀) (hy₀ : y₀ < X) :
    nfp (fun a => ω ^ a) (RnSigmaOmegaOmega.val t₀) ≤ u := by
  have hP0 : 0 < P := P_pos
  have hX1 : 1 < X := (Order.one_le_iff_pos.2 hP0).trans_lt hPX
  set S : Set Ord := {v | v < X ∧ rows 1 v X} with hS
  have hSne : S.Nonempty := ⟨u, hu, huX⟩
  set ρ := sInf S with hρ
  have hρS : ρ ∈ S := csInf_mem hSne
  have hρu : ρ ≤ u := csInf_le' (show u ∈ S from ⟨hu, huX⟩)
  have hρX : ρ < X := hρS.1
  have hρXr : rows 1 ρ X := hρS.2
  have hρow : OpenWall rows ρ := by
    intro v hv z hz hvz
    have hvρ : rows 1 v ρ := RnUpperWitness.rows1_between' hR hv.le hz hvz
    have hvX : rows 1 v X := RnUpperWitness.rows1_trans' hR hvρ hρXr
    exact (not_lt.2 (csInf_le' (show v ∈ S from ⟨hv.trans hρX, hvX⟩))) hv
  have hreach : ∀ z, ρ ≤ z → z ≤ X → rows 1 ρ z := fun z h1 h2 =>
    RnUpperWitness.rows1_between' hR h1 h2 hρXr
  have hρ1 : 1 < ρ := by
    by_contra hle
    rcases Order.le_one_iff.1 (not_lt.1 hle) with h0 | h1
    · exact hardWall_zero hR ρ h0.le X (h0 ▸ hρX) hρXr
    · have : (0 : Ord) + 1 < X := by simpa using hX1
      exact not_rows1_succ hR this (by simpa [h1] using hρXr)
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ1).ne'
  have hlevρ : ρ < ε_ (ω ^ (m : Ord)) := hρu.trans_lt hlev
  have hPeq := P_eq'
  have hmX : (m : Ord) < X := by
    have hlim : ∀ o < X, o + 1 < X := fun _ ho => hXap ho hX1
    have h0X : (0 : Ord) < X := zero_lt_one.trans hX1
    simpa using RnUpperWitness.add_nat_lt hlim h0X m
  have hiso : IsoBelow rows ρ eT (wT + eT + 1) := by
    refine iso_of_zero hR hρow (openWall_e hR) fun c hc _ => ?_
    have hcP : c ≤ P := hPeq ▸ hc
    have hcmX : ρ + c + (m : Ord) < X := hXap (hXap hρX (hcP.trans_lt hPX)) hmX
    refine ⟨iff_of_true (hreach _ le_self_add (le_self_add.trans hcmX.le)) (rows1_e hR hc), ?_⟩
    rcases eq_zero_or_pos c with rfl | hc0
    · simp only [add_zero]
      exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · refine iff_of_false ?_ (not_rows2_e hR hc0)
      exact RnUpperWitness.not_rows2_of_reach_m hR hm hlevρ (lt_add_pos ρ hc0)
        (hreach _ (le_self_add.trans le_self_add) hcmX.le)
  have hstep : ∀ (t : RnSigmaOmegaOmega.Tm) (y : Ord),
      RnSigmaOmegaOmega.Cov rows t 1 y → y < X →
      RnSigmaOmegaOmega.Cov rows t ρ X ∧
        ∃ y', y' < X ∧ RnSigmaOmegaOmega.Cov rows (.wrap t .nil) 1 y' := by
    intro t y hC hyX
    have h1y : (1 : Ord) ≤ y := hC.le
    set d := y - 1 with hd
    have hdy : 1 + d = y := offset_eq h1y
    have hdle : d ≤ y := Ordinal.sub_le_self y 1
    have hroom : ρ + P + 1 + y < X := hXap (hXap (hXap hρX hPX) hX1) hyX
    have hI2 := relative_shift hR hρow hiso (B := y)
      (fun z hz hz' => hreach z hz (hz'.trans hroom).le)
    have hC' : RnSigmaOmegaOmega.Cov rows t (1 + 0) (1 + d) := by simpa [hdy] using hC
    have hC2 := covS_shift hI2 t 0 d (zero_le : (0 : Ord) ≤ d) (Order.lt_add_one_iff.2 hdle) hC'
    rw [add_zero] at hC2
    have hK : ρ ≤ ρ + P + 1 := le_self_add.trans le_self_add
    have hyy : ρ + P + 1 + d < X := ((add_le_add_iff_left _).2 hdle).trans_lt hroom
    have hC3 : RnSigmaOmegaOmega.Cov rows t ρ (ρ + P + 1 + d) := covS_mono t hC2 hK le_rfl
    refine ⟨covS_mono t hC3 le_rfl hyy.le, ρ + P + 1 + d, hyy, ?_⟩
    exact ⟨ρ + P + 1 + d, ⟨ρ, hρ1, hC3, hreach _ (hK.trans le_self_add) hyy.le⟩,
      (le_rfl : ρ + P + 1 + d ≤ ρ + P + 1 + d)⟩
  have htw : ∀ n : ℕ, ∃ y, y < X ∧
      RnSigmaOmegaOmega.Cov rows (RnSigmaOmegaOmega.tw t₀ n) 1 y := by
    intro n
    induction n with
    | zero => exact ⟨y₀, hy₀, hC⟩
    | succ n ih =>
      obtain ⟨y, hyX, hCy⟩ := ih
      exact (hstep _ y hCy hyX).2
  have hbound : ∀ n : ℕ, ω ^ RnSigmaOmegaOmega.val (RnSigmaOmegaOmega.tw t₀ n) ≤ ρ := by
    intro n
    obtain ⟨y, hyX, hCy⟩ := htw n
    have hcov := (hstep _ y hCy hyX).1
    exact Ordinal.le_of_dvd hρ0 (RnSigmaOmegaOmega.rank hR _ _ rfl ρ X hρXr hcov)
  refine nfp_le fun n => ?_
  refine le_trans ?_ hρu
  rw [← RnSigmaOmegaOmega.val_tw]
  exact (right_le_opow _ one_lt_omega0).trans (hbound n)

/-- Auxiliary `Σ₂` matrix for `∃ x, (∀ z, x ≤ z → x ≤₁ z) ∧ (∀ v₀..v_{n-1} y, (∀ i < n, v_i ≤ y) → ¬ p(v, y, x))`. -/
def reachAvoidMx (n : ℕ) (p : OriginalProblems.Patterns.Matrix) :
    OriginalProblems.Patterns.Matrix :=
  let f : ℕ → ℕ := fun i => if i < n then i else if i = n then n else n + 2
  .conj
    (.neg (.conj (.le (n + 2) (n + 1)) (.neg (.row 1 (n + 2) (n + 1)))))
    (.neg (.conj (RnNest.conjRange (fun i => .le i n) n) (RnDepthTwo.ren f p)))

theorem reachAvoidMx_inScope {n : ℕ} {p : OriginalProblems.Patterns.Matrix}
    (hs : p.inScope (n + 2)) :
    (reachAvoidMx n p).inScope ([1, n + 2].sum + 0) := by
  have he : [1, n + 2].sum + 0 = n + 3 := by simp; omega
  rw [he]
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
    ⟨RnNest.conjRange_scope (by omega) _ n (fun j hj => ⟨by omega, by omega⟩),
      RnDepthTwo.ren_scope (fun i hi => by split_ifs <;> omega) p hs⟩⟩

theorem sigma_reachAvoidMx {Φ : Ord → Ord → Prop} {n : ℕ}
    {p : OriginalProblems.Patterns.Matrix} (hs : p.inScope (n + 2))
    (hp : ∀ u y, Φ u y ↔ ∃ v : ℕ → Ord, (∀ i < n, v i ≤ y) ∧ v n = y ∧ v (n + 1) = u ∧
      p.eval rows (· ≤ 2) false v) (bound : Ord) :
    sigma rows (· ≤ 2) false bound (reachAvoidMx n p) [1, n + 2] (fun _ => 0) ↔
      ∃ x < bound, (∀ z, x ≤ z → z < bound → rows 1 x z) ∧ (∀ y < bound, ¬ Φ x y) := by
  rw [sigma_two]
  constructor
  · rintro ⟨a, ha, hall⟩
    refine ⟨a 0, ha 0, ?_, ?_⟩
    · intro z hxz hz
      let yv : Fin (n + 2) → Ord := fun i => if i.val = n + 1 then z else a 0
      have hyv : ∀ i, yv i < bound := fun i => by
        dsimp [yv]; split_ifs; exact hz; exact ha 0
      have h := (hall yv hyv).1
      simp only [OriginalProblems.Patterns.Matrix.eval, not_and] at h
      have hz_eq : push (n + 2) yv (push 1 a (fun _ => 0)) (n + 1) = z := by simp [push, yv]
      have hx_eq : push (n + 2) yv (push 1 a (fun _ => 0)) (n + 2) = a 0 := by simp [push]
      rw [hz_eq, hx_eq] at h
      by_contra hnr
      exact h hxz (fun _ => hnr)
    · intro y hy hΦ
      obtain ⟨w, hw1, hw2, hw3, hw4⟩ := (hp (a 0) y).1 hΦ
      let yv : Fin (n + 2) → Ord := fun i =>
        if i.val < n then w i.val else if i.val = n then y else a 0
      have hyv : ∀ i, yv i < bound := fun i => by
        dsimp [yv]
        split_ifs with h1 h2
        · exact (hw1 i.val h1).trans_lt hy
        · exact hy
        · exact ha 0
      have h := (hall yv hyv).2
      simp only [OriginalProblems.Patterns.Matrix.eval, not_and] at h
      apply h
      · rw [RnNest.conjRange_eval]
        intro j hj
        have h1 : push (n + 2) yv (push 1 a (fun _ => 0)) j = w j := by
          simp [push, yv, hj, show j < n + 2 by omega]
        have h2 : push (n + 2) yv (push 1 a (fun _ => 0)) n = y := by
          simp [push, yv, show n < n + 2 by omega]
        change push (n + 2) yv (push 1 a (fun _ => 0)) j ≤
          push (n + 2) yv (push 1 a (fun _ => 0)) n
        rw [h1, h2]
        exact hw1 j hj
      · rw [RnDepthTwo.ren_eval]
        refine (RnDepthTwo.eval_congr (m := n + 2) (fun i hi => ?_) p hs).1 hw4
        by_cases h1 : i < n
        · simp [push, yv, h1, show i < n + 2 by omega]
        · by_cases h2 : i = n
          · subst h2; simp [push, yv, hw2]
          · have h3 : i = n + 1 := by omega
            subst h3
            simp [push, hw3, show ¬ (n + 1 < n) by omega]
  · rintro ⟨x, hx, hreach, havoid⟩
    refine ⟨fun _ => x, fun _ => hx, fun yv hyv => ?_⟩
    simp only [reachAvoidMx, OriginalProblems.Patterns.Matrix.eval, not_and]
    constructor
    · intro hle hnr
      have hx_eq : push (n + 2) yv (push 1 (fun _ => x) (fun _ => 0)) (n + 2) = x := by simp [push]
      have hz_eq : push (n + 2) yv (push 1 (fun _ => x) (fun _ => 0)) (n + 1) =
          yv ⟨n + 1, by omega⟩ := by simp [push]
      rw [hx_eq, hz_eq] at hle hnr
      exact hnr (by decide) (hreach _ hle (hyv ⟨n + 1, by omega⟩))
    · intro hle hev
      rw [RnNest.conjRange_eval] at hle
      rw [RnDepthTwo.ren_eval] at hev
      apply havoid (yv ⟨n, by omega⟩) (hyv ⟨n, by omega⟩)
      refine (hp x (yv ⟨n, by omega⟩)).2 ⟨fun i =>
        push (n + 2) yv (push 1 (fun _ => x) (fun _ => 0))
          (if i < n then i else if i = n then n else n + 2),
        fun i hi => ?_, ?_, ?_, hev⟩
      · have := hle i hi
        simp only [if_pos hi]
        simpa [OriginalProblems.Patterns.Matrix.eval, push, show i < n + 2 by omega,
          show n < n + 2 by omega] using this
      · simp [push]
      · simp [push, show ¬ (n + 1 < n) by omega]

theorem sigma2_reach_avoid_ex (hR : presents (· ≤ 2) false rows) {Φ : Ord → Ord → Prop}
    (hΦ : RnDepthTwo.Ex rows Φ) {a b : Ord} (hab : a < b) (h2 : rows 2 a b)
    (hreach : ∀ z, a ≤ z → z < b → rows 1 a z)
    (havoid : ∀ y < b, ¬ Φ a y) :
    ∃ x < a, (∀ z, x ≤ z → z < a → rows 1 x z) ∧ (∀ y < a, ¬ Φ x y) := by
  obtain ⟨n, p, hs, hp⟩ := hΦ
  have key := ((hR.2 2 two_pos le_rfl a b).1 h2).2 [1, n + 2] (by simp) 0
    (reachAvoidMx n p) (reachAvoidMx_inScope hs) (fun _ => 0)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  rw [sigma_reachAvoidMx hs hp, sigma_reachAvoidMx hs hp] at key
  exact key.2 ⟨a, hab, hreach, havoid⟩

/-- Left-cancellation of `rows 2`: if `u ≤ X ≤ Y` and `rows 2 u Y` and `rows 2 X Y`, then `rows 2 u X`. -/
theorem rows2_left_cancel (hR : presents (· ≤ 2) false rows) {u X Y : Ord}
    (huX : u ≤ X) (_hXY : X ≤ Y) (h2uY : rows 2 u Y) (h2XY : rows 2 X Y) :
    rows 2 u X := by
  rw [hR.2 2 two_pos le_rfl]
  refine ⟨huX, fun blocks hlen n p hs v hv => ?_⟩
  have h1 := ((hR.2 2 two_pos le_rfl u Y).1 h2uY).2 blocks hlen n p hs v hv
  have h2 := ((hR.2 2 two_pos le_rfl X Y).1 h2XY).2 blocks hlen n p hs v
    (fun i hi => (hv i hi).trans_le huX)
  exact h1.trans h2.symm

/-- If `a <₂ b` is the least proper `rows 2`-target of `a`, then `¬ rows 1 b (b + 1)`. -/
theorem not_rows1_succ_of_least_rowTwo (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (hab : a < b) (h2 : rows 2 a b) (hleast : ∀ z, a < z → z < b → ¬ rows 2 a z) :
    ¬ rows 1 b (b + 1) := by
  intro h1
  let mx : OriginalProblems.Patterns.Matrix :=
    .neg (.conj (.conj (.le 1 0) (.neg (.eqn 1 0))) (.row 2 1 0))
  have hs : mx.inScope ([1].sum + 1) := by
    simp [mx, OriginalProblems.Patterns.Matrix.inScope]
  have key := ((hR.2 1 one_pos (by decide) b (b + 1)).1 h1).2 [1] (by simp) 1 mx hs
    (fun _ => a) (fun _ _ => hab)
  have hT : sigma rows (· ≤ 2) false (b + 1) mx [1] (fun _ => a) := by
    refine ⟨fun _ => b, fun _ => lt_add_one b, ?_⟩
    simp only [sigma, mx, OriginalProblems.Patterns.Matrix.eval, not_not]
    exact ⟨⟨hab.le, hab.ne⟩, by decide, h2⟩
  obtain ⟨z, hz, hev⟩ := key.2 hT
  simp only [sigma, mx, OriginalProblems.Patterns.Matrix.eval, not_not] at hev
  exact hleast (z 0) (lt_of_le_of_ne hev.1.1 hev.1.2) (hz 0) hev.2.2

/-- No proper `rows 2` pair can end at a successor ordinal. -/
theorem not_rows2_succ_right (hR : presents (· ≤ 2) false rows) {x y : Ord}
    (hxy : x < y + 1) : ¬ rows 2 x (y + 1) := by
  by_cases hs : ∃ z, z + 1 = x
  · obtain ⟨z, rfl⟩ := hs
    exact fun h2 => not_rows1_succ hR hxy (rows2_rows1 hR h2)
  · exact RnAnFamily.not_rows2_succ_target hR (fun z hz => hs ⟨z, hz⟩)

/-! ### 2. Unified `BlockData` engine over `RnSigmaOmegaOmega.Tm` / `Cov` -/

structure BlockData (rows : Rows) (E : Ord) (m : ℕ) : Prop where
  hm : 1 ≤ m
  ow : OpenWall rows E
  ap : IsPrincipal (· + ·) E
  gtP : P < E
  lev : E * ω < ε_ (ω ^ (m : Ord))
  reach : ∀ c < E, rows 1 E (E + c)
  avoid : ∀ l : Ord, 0 < l → l < E → (∀ o < l, o + 1 < l) →
    ∃ (δ : Ord) (t : RnSigmaOmegaOmega.Tm), 0 < δ ∧ δ < E ∧ (∀ c < l, rows 1 δ (δ + c)) ∧
      δ < ω ^ RnSigmaOmegaOmega.val t ∧ (∃ y < E, RnSigmaOmegaOmega.Cov rows t 1 y)

section BlockEngine

variable {E : Ord} {m : ℕ}

theorem BlockData.one_lt (D : BlockData rows E m) : (1 : Ord) < E :=
  (Order.one_le_iff_pos.2 P_pos).trans_lt D.gtP

theorem BlockData.pos (D : BlockData rows E m) : 0 < E :=
  zero_lt_one.trans D.one_lt

theorem BlockData.lim (D : BlockData rows E m) : ∀ o < E, o + 1 < E :=
  fun _ ho => D.ap ho D.one_lt

theorem BlockData.isoE (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    IsoBelow rows E eT (wT + eT + 1) :=
  isoE_of_principal hR D.ow D.ap D.one_lt D.gtP

theorem BlockData.mul_nat_lt_omega (D : BlockData rows E m) (k : ℕ) : E * (k : Ord) < E * ω :=
  (mul_lt_mul_iff_right₀ D.pos).2 (natCast_lt_omega0 k)

theorem BlockData.mul_nat_strictMono (D : BlockData rows E m) {j k : ℕ} (h : j < k) :
    E * (j : Ord) < E * (k : Ord) :=
  (mul_lt_mul_iff_right₀ D.pos).2 (by exact_mod_cast h)

theorem BlockData.nat_lt_of_mul_lt (_D : BlockData rows E m) {j k : ℕ}
    (h : E * (j : Ord) < E * (k : Ord)) : j < k := by
  by_contra hjk
  exact (not_lt.2 (mul_le_mul_right (by exact_mod_cast not_lt.1 hjk) E)) h

theorem BlockData.exists_block_above (D : BlockData rows E m) {α : Ord} (hα : α < E * ω) :
    ∃ k : ℕ, α < E * ((k + 1 : ℕ) : Ord) := by
  obtain ⟨k, hk⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt D.pos.ne').1 hα)
  refine ⟨k, ?_⟩
  have := Ordinal.lt_mul_succ_div α D.pos.ne'
  rwa [hk, Order.succ_eq_add_one, ← Nat.cast_succ] at this

theorem BlockData.le_mul_nat (_D : BlockData rows E m) {k : ℕ} (hk : 1 ≤ k) :
    E ≤ E * (k : Ord) := by
  have : (1 : Ord) ≤ (k : Ord) := by exact_mod_cast hk
  simpa using mul_le_mul_right this E

theorem BlockData.omega_principal (D : BlockData rows E m) :
    IsPrincipal (· + ·) (E * ω) := by
  intro a b ha hb
  obtain ⟨k, hk⟩ := D.exists_block_above ha
  obtain ⟨j, hj⟩ := D.exists_block_above hb
  calc a + b
      ≤ E * ((k + 1 : ℕ) : Ord) + b := add_le_add hk.le le_rfl
    _ < E * ((k + 1 : ℕ) : Ord) + E * ((j + 1 : ℕ) : Ord) := (add_lt_add_iff_left _).2 hj
    _ = E * (((k + 1 + (j + 1) : ℕ) : Ord)) := by rw [← mul_add, ← Nat.cast_add]
    _ < E * ω := D.mul_nat_lt_omega _

theorem BlockData.one_lt_mul_omega (D : BlockData rows E m) : (1 : Ord) < E * ω :=
  D.one_lt.trans_le (Ordinal.le_mul_left _ omega0_pos)

theorem BlockData.omega_not_succ (D : BlockData rows E m) : ∀ z : Ord, z + 1 ≠ E * ω :=
  not_succ_of_principal D.omega_principal D.one_lt_mul_omega

theorem BlockData.blocks (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    ∀ k : ℕ, 1 ≤ k → rows 1 E (E * (k : Ord)) ∧
      ∀ c < E, rows 1 (E * (k : Ord)) (E * (k : Ord) + c) := by
  intro k hk
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [zero_add, Nat.cast_one, mul_one]
      exact ⟨rows_refl hR one_pos (by decide) _, D.reach⟩
    obtain ⟨hchain, hblk⟩ := ih hk0
    have hfull : rows 1 (E * (k : Ord)) (E * ((k + 1 : ℕ) : Ord)) := by
      rw [eps_mul_succ']
      exact RnUpperWitness.reach_closed_block hR D.lim D.pos hblk
    have hchain' : rows 1 E (E * ((k + 1 : ℕ) : Ord)) :=
      RnUpperWitness.rows1_trans' hR hchain hfull
    refine ⟨hchain', ?_⟩
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ihc =>
    intro hc
    have hsplit : E * ((k + 1 : ℕ) : Ord) + c = E + (E * (k : Ord) + c) := by
      rw [eps_mul_succ, add_assoc]
    have hreach : ∀ z, E ≤ z → z < E + (E * (k : Ord) + c) → rows 1 E z := by
      intro z hz hz'
      rw [← hsplit] at hz'
      rcases le_or_gt z (E * ((k + 1 : ℕ) : Ord)) with hle | hgt
      · exact RnUpperWitness.rows1_between' hR hz hle hchain'
      · have hd := offset_eq hgt.le
        set d := z - E * ((k + 1 : ℕ) : Ord)
        have hdc : d < c := by
          rw [← hd] at hz'; exact (add_lt_add_iff_left _).1 hz'
        rw [← hd]
        exact RnUpperWitness.rows1_trans' hR hchain' (ihc d hdc (hdc.trans hc))
    have hP1 : P + 1 ≤ E * (k : Ord) :=
      (Order.add_one_le_of_lt D.gtP).trans (D.le_mul_nat hk0)
    have key := translate hR D.ow D.ap D.one_lt D.gtP hP1 le_self_add hreach (Or.inl rfl)
    rw [eps_mul_succ, add_assoc, key]
    exact hblk c hc

theorem BlockData.step_full (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {k : ℕ} (hk : 1 ≤ k) :
    rows 1 (E * (k : Ord)) (E * ((k + 1 : ℕ) : Ord)) := by
  rw [eps_mul_succ']
  exact RnUpperWitness.reach_closed_block hR D.lim D.pos (D.blocks hR k hk).2

theorem BlockData.chain (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    rows 1 (E * (j : Ord)) (E * (k : Ord)) := by
  induction k, hjk using Nat.le_induction with
  | base => exact rows_refl hR one_pos (by decide) _
  | succ k hjk ih => exact RnUpperWitness.rows1_trans' hR ih (D.step_full hR (hj.trans hjk))

theorem BlockData.chain_omega (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {j : ℕ} (hj : 1 ≤ j) :
    rows 1 (E * (j : Ord)) (E * ω) := by
  refine RnKappaIndex.rows1_closed hR (D.mul_nat_lt_omega j).le fun α hα => ?_
  obtain ⟨k, hk⟩ := D.exists_block_above hα
  refine ⟨E * ((k + 1 + j : ℕ) : Ord), hk.trans_le ?_, D.mul_nat_lt_omega _,
    D.chain hR hj (by omega)⟩
  exact mul_le_mul_right (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + j)) E

/-- Inside block 1 of any additively principal open wall `E > P` reaching `[E, E + E)`,
no interior point `E + b` (`0 < b < E`) reaches `E + E`. -/
theorem inside_first_block (hR : presents (· ≤ 2) false rows) {E : Ord}
    (hEow : OpenWall rows E) (hEap : IsPrincipal (· + ·) E) (hPE : P < E)
    (hEreach : ∀ c < E, rows 1 E (E + c)) {b : Ord} (hb0 : 0 < b) (hbE : b < E) :
    ¬ rows 1 (E + b) (E + E) := by
  have hE1 : (1 : Ord) < E := (Order.one_le_iff_pos.2 P_pos).trans_lt hPE
  intro h
  by_cases hb : P + 1 ≤ b
  · have key := translate hR hEow hEap hE1 hPE hb hbE.le (fun z hz hz' => by
        have hd := offset_eq hz
        rw [← hd] at hz' ⊢
        exact hEreach _ ((add_lt_add_iff_left _).1 hz')) (Or.inl rfl)
    exact hEow b hbE E le_rfl (key.1 h)
  · have hbP : b ≤ wT + eT := by
      have := Order.lt_add_one_iff.1 (not_le.1 hb)
      rwa [P_eq'] at this
    have hint := RnAnFamily.interior_of_iso hR hEow
      (isoE_of_principal hR hEow hEap hE1 hPE) hb0 hbP
    apply hint
    refine RnUpperWitness.rows1_between' hR ?_ ?_ h
    · calc E + b ≤ E + (wT + eT) := (add_le_add_iff_left _).2 hbP
        _ = E + wT + eT := (add_assoc _ _ _).symm
        _ ≤ E + wT + eT + 1 := le_self_add
    · calc E + wT + eT + 1 = E + (P + 1) := by
            rw [P_eq', add_assoc E wT eT, add_assoc E (wT + eT) 1]
        _ ≤ E + E := (add_le_add_iff_left _).2 (Order.add_one_le_of_lt hPE)

theorem BlockData.inside_block (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    ∀ j : ℕ, 1 ≤ j → ∀ b : Ord, 0 < b → b < E →
      ¬ rows 1 (E * (j : Ord) + b) (E * ((j + 1 : ℕ) : Ord)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro b hb0 hbE h
    simp only [Nat.cast_one, mul_one] at h
    rw [eps_mul_succ, Nat.cast_one, mul_one] at h
    exact inside_first_block hR D.ow D.ap D.gtP D.reach hb0 hbE h
  | succ j hj ih =>
    intro b hb0 hbE h
    have hx : P + 1 ≤ E * (j : Ord) + b :=
      ((Order.add_one_le_of_lt D.gtP).trans (D.le_mul_nat hj)).trans le_self_add
    have hxx' : E * (j : Ord) + b ≤ E * ((j + 1 : ℕ) : Ord) := by
      rw [eps_mul_succ']; exact (add_le_add_iff_left _).2 hbE.le
    have hreach : ∀ z, E ≤ z → z < E + E * ((j + 1 : ℕ) : Ord) → rows 1 E z := by
      intro z hz hz'
      rw [← eps_mul_succ] at hz'
      have := D.chain hR (le_refl 1) (show 1 ≤ j + 1 + 1 by omega)
      simp only [Nat.cast_one, mul_one] at this
      exact RnUpperWitness.rows1_between' hR hz hz'.le this
    have key := translate hR D.ow D.ap D.one_lt D.gtP hx hxx' hreach (Or.inl rfl)
    have e1 : E * ((j + 1 : ℕ) : Ord) + b = E + (E * (j : Ord) + b) := by
      rw [eps_mul_succ, add_assoc]
    have e2 : E * ((j + 1 + 1 : ℕ) : Ord) = E + E * ((j + 1 : ℕ) : Ord) :=
      eps_mul_succ E (j + 1)
    rw [e1, e2] at h
    exact ih b hb0 hbE (key.1 h)

theorem BlockData.reacher_eq (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {u y Y : Ord} (_huY : u < Y) (hYy : Y ≤ y)
    (hYmul : ∀ j : ℕ, E * (j : Ord) ≤ u → E * ((j + 1 : ℕ) : Ord) ≤ Y)
    (hu : u < E * ω) (h : rows 1 u y) : ∃ j : ℕ, 1 ≤ j ∧ u = E * (j : Ord) := by
  obtain ⟨n, hn⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt D.pos.ne').1 hu)
  have hdm := Ordinal.div_add_mod u E
  rw [hn] at hdm
  set b := u % E with hb
  have hbE : b < E := Ordinal.mod_lt u D.pos.ne'
  have hnu : E * (n : Ord) ≤ u := by rw [← hdm]; exact le_self_add
  have hY := hYmul n hnu
  have huE : u < E * ((n + 1 : ℕ) : Ord) := by
    rw [← hdm, eps_mul_succ']; exact (add_lt_add_iff_left _).2 hbE
  have hreach : rows 1 u (E * ((n + 1 : ℕ) : Ord)) :=
    RnUpperWitness.rows1_between' hR huE.le (hY.trans hYy) h
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, mul_zero, zero_add] at hdm
    simp only [zero_add, Nat.cast_one, mul_one] at hreach
    exact absurd hreach (D.ow u (by rw [← hdm]; exact hbE) E le_rfl)
  · rcases eq_zero_or_pos b with hb0 | hb0
    · exact ⟨n, hn0, by rw [← hdm, hb0, add_zero]⟩
    · rw [← hdm] at hreach
      exact absurd hreach (D.inside_block hR n hn0 b hb0 hbE)

theorem BlockData.hYmul_nat (D : BlockData rows E m) {k : ℕ} :
    ∀ u < E * (k : Ord), ∀ j : ℕ, E * (j : Ord) ≤ u →
      E * ((j + 1 : ℕ) : Ord) ≤ E * (k : Ord) := by
  intro u hu j hj
  have : j < k := D.nat_lt_of_mul_lt (hj.trans_lt hu)
  exact mul_le_mul_right (by exact_mod_cast this) E

theorem BlockData.hYmul_omega (D : BlockData rows E m) :
    ∀ u < E * ω, ∀ j : ℕ, E * (j : Ord) ≤ u →
      E * ((j + 1 : ℕ) : Ord) ≤ E * ω :=
  fun _ _ j _ => (D.mul_nat_lt_omega (j + 1)).le

theorem BlockData.root_succ_lt_omega (D : BlockData rows E m) (j : ℕ) :
    E * (j : Ord) + 1 < E * ω :=
  (((add_lt_add_iff_left _).2 D.one_lt).trans_eq (eps_mul_succ' E j).symm).trans
    (D.mul_nat_lt_omega (j + 1))

theorem BlockData.rootSource (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {j : ℕ} (hj : 1 ≤ j) {y : Ord} (hjy : E * (j : Ord) + 1 < y)
    (hreach : ∀ z, E * (j : Ord) ≤ z → z < y → rows 1 (E * (j : Ord)) z) :
    ¬ rows 2 (E * (j : Ord)) y := by
  refine not_rows2_of_reach_param hR (p := E * ((j - 1 : ℕ) : Ord))
    (D.mul_nat_strictMono (by omega)) hjy hreach fun x hpx hxs hxr => ?_
  obtain ⟨i, hi, rfl⟩ := D.reacher_eq hR hxs le_rfl (D.hYmul_nat x hxs)
    (hxs.trans (D.mul_nat_lt_omega j)) hxr
  have h1 := D.nat_lt_of_mul_lt hpx
  have h2 := D.nat_lt_of_mul_lt hxs
  omega

theorem BlockData.cov_in_block (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {t : RnSigmaOmegaOmega.Tm} {y : Ord} (hy : y < E)
    (hC : RnSigmaOmegaOmega.Cov rows t 1 y) :
    ∀ j : ℕ, 1 ≤ j →
      ∃ z < E * ((j + 1 : ℕ) : Ord), RnSigmaOmegaOmega.Cov rows t (E * (j : Ord)) z := by
  have h1y : (1 : Ord) ≤ y := hC.le
  set d := y - 1 with hd
  have hdy : 1 + d = y := offset_eq h1y
  have hdle : d ≤ y := Ordinal.sub_le_self y 1
  have hroom : P + 1 + y < E := D.ap (D.ap D.gtP D.one_lt) hy
  have hI1 := relative_shift hR D.ow (D.isoE hR) (B := y)
    (fun z hz hz' => by
      have hdz := offset_eq hz
      rw [← hdz] at hz' ⊢
      have hlt : z - E < E := by
        have : E + (z - E) < E + (P + 1 + y) := by simpa [add_assoc] using hz'
        exact ((add_lt_add_iff_left E).1 this).trans hroom
      exact D.reach _ hlt)
  have hC' : RnSigmaOmegaOmega.Cov rows t (1 + 0) (1 + d) := by simpa [hdy] using hC
  have hC1 := covS_shift hI1 t 0 d (zero_le : (0 : Ord) ≤ d) (Order.lt_add_one_iff.2 hdle) hC'
  rw [add_zero] at hC1
  have hP1d : P + 1 + d < E := ((add_le_add_iff_left _).2 hdle).trans_lt hroom
  intro j hj
  have hI_j : IsoBelow rows (E * (j : Ord)) E E :=
    RnUpperWitness.blockIso_lt hR D.hm D.lim
      ((D.mul_nat_lt_omega j).trans D.lev)
      ((D.le_mul_nat le_rfl |>.trans_lt (D.mul_nat_lt_omega 1)).trans D.lev)
      (D.blocks hR j hj).2 D.reach
  have hC1' : RnSigmaOmegaOmega.Cov rows t (E + (P + 1)) (E + (P + 1 + d)) := by
    simpa [add_assoc] using hC1
  have hCj := covS_shift hI_j t (P + 1) (P + 1 + d) le_self_add hP1d hC1'
  refine ⟨E * (j : Ord) + (P + 1 + d), ?_, covS_mono t hCj le_self_add le_rfl⟩
  rw [eps_mul_succ']
  exact (add_lt_add_iff_left _).2 hP1d

theorem BlockData.limitAtoms (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    ∀ l : Ord, 0 < l → l < E → (∀ o < l, o + 1 < l) →
      rows 1 (E * ω) (E * ω + l) → ¬ rows 2 (E * ω) (E * ω + l) := by
  intro l hl0 hlE hlim h1 h2
  obtain ⟨δ, t, hδ0, hδE, hδreach, hδlt, y, hyE, hCy⟩ := D.avoid l hl0 hlE hlim
  have hδlev : δ < ε_ (ω ^ (m : Ord)) :=
    (hδE.trans (D.le_mul_nat le_rfl |>.trans_lt (D.mul_nat_lt_omega 1))).trans D.lev
  have hI : IsoBelow rows δ (E * ω) l :=
    RnUpperWitness.blockIso_lt hR D.hm hlim hδlev D.lev hδreach
      (fun c hc => RnUpperWitness.rows1_between' hR le_self_add ((add_le_add_iff_left _).2 hc.le) h1)
  have havoid : ∀ z < E * ω + l, ¬ RnSigmaOmegaOmega.Cov rows t (E * ω) z := by
    intro z hz hCz
    have hle : E * ω ≤ z := hCz.le
    have hdz := offset_eq hle
    set b := z - E * ω
    have hbl : b < l := by rw [← hdz] at hz; exact (add_lt_add_iff_left _).1 hz
    rw [← hdz] at hCz
    have hCz' : RnSigmaOmegaOmega.Cov rows t (E * ω + 0) (E * ω + b) := by simpa using hCz
    have hCδ := covS_shift hI t 0 b (zero_le : (0 : Ord) ≤ b) hbl hCz'
    rw [add_zero] at hCδ
    have hdvd := RnSigmaOmegaOmega.rank hR (RnSigmaOmegaOmega.val t) t rfl δ (δ + b)
      (hδreach b hbl) hCδ
    exact (not_le.2 hδlt) (Ordinal.le_of_dvd hδ0.ne' hdvd)
  have hreach_all : ∀ z, E * ω ≤ z → z < E * ω + l → rows 1 (E * ω) z :=
    fun z hz hzl => RnUpperWitness.rows1_between' hR hz hzl.le h1
  obtain ⟨x, hx, hxreach, hxavoid⟩ :=
    sigma2_reach_avoid_ex hR (RnSigmaOmegaOmega.Cov.ex t) (lt_add_pos _ hl0) h2 hreach_all havoid
  have hxlim : ∀ q < E * ω, ∃ d < E * ω, q < d := fun q hq =>
    ⟨q + 1, D.omega_principal hq D.one_lt_mul_omega, lt_add_one q⟩
  have hxω : rows 1 x (E * ω) :=
    Proofs.N61.rowOne_right_at_limit hR (by decide) hx hxlim (fun d hxd hd => hxreach d hxd hd)
  obtain ⟨j, hj, rfl⟩ := D.reacher_eq hR hx le_rfl (D.hYmul_omega x hx) hx hxω
  obtain ⟨z, hz, hCz⟩ := D.cov_in_block hR hyE hCy j hj
  exact hxavoid z (hz.trans (D.mul_nat_lt_omega (j + 1))) hCz

theorem BlockData.constAbove_root (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {Y B : Ord} (hYω : Y ≤ E * ω)
    (hYmul : ∀ u < Y, ∀ j : ℕ, E * (j : Ord) ≤ u → E * ((j + 1 : ℕ) : Ord) ≤ Y)
    (hroot : ∀ j : ℕ, 1 ≤ j → E * (j : Ord) < Y → ∀ y, Y ≤ y → y < Y + B →
      rows 1 (E * (j : Ord)) y ∧ ¬ rows 2 (E * (j : Ord)) y) :
    ConstAbove rows Y B := by
  intro u hu y z hy hy' hz hz'
  by_cases hroot' : ∃ j : ℕ, 1 ≤ j ∧ u = E * (j : Ord)
  · obtain ⟨j, hj, rfl⟩ := hroot'
    obtain ⟨h1, h2⟩ := hroot j hj hu y hy hy'
    obtain ⟨h1', h2'⟩ := hroot j hj hu z hz hz'
    exact ⟨iff_of_true h1 h1', iff_of_false h2 h2'⟩
  · have hno : ∀ w, Y ≤ w → ¬ rows 1 u w := fun w hw hr =>
      hroot' (D.reacher_eq hR hu hw (hYmul u hu) (hu.trans_le hYω) hr)
    exact ⟨iff_of_false (hno y hy) (hno z hz),
      iff_of_false (fun h => hno y hy (rows2_rows1 hR h))
        (fun h => hno z hz (rows2_rows1 hR h))⟩

theorem BlockData.hroot_nat (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ j : ℕ, 1 ≤ j → E * (j : Ord) < E * (k : Ord) → ∀ y, E * (k : Ord) ≤ y →
      y < E * (k : Ord) + E →
      rows 1 (E * (j : Ord)) y ∧ ¬ rows 2 (E * (j : Ord)) y := by
  intro j hj hjk y hy hy'
  have hjk' : j ≤ k := (D.nat_lt_of_mul_lt hjk).le
  have hreach : ∀ z, E * (j : Ord) ≤ z → z < E * (k : Ord) + E →
      rows 1 (E * (j : Ord)) z := by
    intro z hz hz'
    rcases lt_or_ge z (E * (k : Ord)) with hzk | hzk
    · exact RnUpperWitness.rows1_between' hR hz hzk.le (D.chain hR hj hjk')
    · have hd := offset_eq hzk
      rw [← hd] at hz' ⊢
      exact RnUpperWitness.rows1_trans' hR (D.chain hR hj hjk')
        ((D.blocks hR k hk).2 _ ((add_lt_add_iff_left _).1 hz'))
  refine ⟨hreach y (hjk.le.trans hy) hy', ?_⟩
  have hym : y + (m : Ord) < E * (k : Ord) + E := by
    have hd := offset_eq hy
    rw [← hd] at hy' ⊢
    rw [add_assoc]
    exact (add_lt_add_iff_left _).2 (RnUpperWitness.add_nat_lt D.lim ((add_lt_add_iff_left _).1 hy') m)
  refine RnUpperWitness.not_rows2_of_reach_m hR D.hm
    ((D.mul_nat_lt_omega j).trans D.lev) (hjk.trans_le hy) ?_
  exact hreach (y + (m : Ord)) ((hjk.le.trans hy).trans le_self_add) hym

theorem BlockData.hroot_omega (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {B : Ord} (htop : ∀ a < B, rows 1 (E * ω) (E * ω + a)) :
    ∀ j : ℕ, 1 ≤ j → E * (j : Ord) < E * ω → ∀ y, E * ω ≤ y → y < E * ω + B →
      rows 1 (E * (j : Ord)) y ∧ ¬ rows 2 (E * (j : Ord)) y := by
  intro j hj _ y hy hy'
  have hreach : ∀ z, E * (j : Ord) ≤ z → z < E * ω + B → rows 1 (E * (j : Ord)) z := by
    intro z hz hz'
    rcases lt_or_ge z (E * ω) with hzk | hzk
    · exact RnUpperWitness.rows1_between' hR hz hzk.le (D.chain_omega hR hj)
    · have hd := offset_eq hzk
      rw [← hd] at hz' ⊢
      exact RnUpperWitness.rows1_trans' hR (D.chain_omega hR hj)
        (htop _ ((add_lt_add_iff_left _).1 hz'))
  refine ⟨hreach y ((D.mul_nat_lt_omega j).le.trans hy) hy', ?_⟩
  have hjy : E * (j : Ord) + 1 < y := (D.root_succ_lt_omega j).trans_le hy
  exact D.rootSource hR hj hjy fun z hz hzy => hreach z hz (hzy.trans hy')

theorem BlockData.top (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    ∀ c < E, rows 1 (E * ω) (E * ω + c) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
  intro hc
  have hX0 : 0 < E * ω := zero_lt_one.trans D.one_lt_mul_omega
  have hzeroX : ∀ c', c' < c → 0 < c' → ¬ rows 2 (E * ω) (E * ω + c') := by
    intro c' hc' hc'0
    by_cases hs : ∃ z, z + 1 = c'
    · obtain ⟨z, rfl⟩ := hs
      rw [← add_assoc]
      exact RnAnFamily.not_rows2_succ_target hR D.omega_not_succ
    · refine D.limitAtoms hR c' hc'0 (hc'.trans hc) (fun o ho => ?_) (ih c' hc' (hc'.trans hc))
      rcases (Order.add_one_le_of_lt ho).lt_or_eq with h2 | h2
      · exact h2
      · exact absurd ⟨o, h2⟩ hs
  refine rows1_of_copies hR hX0 fun γ hγ => ?_
  obtain ⟨K, hK⟩ := D.exists_block_above hγ
  have hk1 : 1 ≤ K + 1 := by omega
  set k := K + 1 with hk
  have hblkk := (D.blocks hR k hk1).2
  have hkE : ∀ a < E, E * (k : Ord) + a < E * ω := fun a ha =>
    (((add_lt_add_iff_left _).2 ha).trans_eq (eps_mul_succ' E k).symm).trans
      (D.mul_nat_lt_omega _)
  refine ⟨E * (k : Ord), hK, (hkE c hc).le, ?_, ?_⟩
  · intro a d had hdc
    have hdE : d < E := hdc.trans hc
    have hiso : IsoBelow rows (E * (k : Ord)) (E * ω) (d + 1) := by
      refine iso_of_zeroC hR
        (D.constAbove_root hR (D.mul_nat_lt_omega k).le D.hYmul_nat
          (fun j hj hjk y hy hy' => D.hroot_nat hR hk1 j hj hjk y hy
            (hy'.trans ((add_lt_add_iff_left _).2 hdE))))
        (D.constAbove_root hR le_rfl D.hYmul_omega
          (D.hroot_omega hR fun a' ha' => ih a' (ha'.trans hdc) ((ha'.trans hdc).trans hc)))
        fun c' hc' _ => ?_
      have hc'c : c' < c := hc'.trans_lt hdc
      refine ⟨iff_of_true (hblkk c' (hc'c.trans hc)) (ih c' hc'c (hc'c.trans hc)), ?_⟩
      rcases eq_zero_or_pos c' with h0 | hc'0
      · rw [h0, add_zero, add_zero]
        exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
      · refine iff_of_false ?_ (hzeroX c' hc'c hc'0)
        refine RnUpperWitness.not_rows2_of_reach_m hR D.hm
          ((D.mul_nat_lt_omega k).trans D.lev) (lt_add_pos _ hc'0) ?_
        rw [add_assoc]
        exact hblkk (c' + (m : Ord)) (RnUpperWitness.add_nat_lt D.lim (hc'c.trans hc) m)
    exact hiso a d had (lt_add_one d)
  · intro u hu a ha k' hk'
    have huk : u < E * (k : Ord) := hu.trans_lt hK
    by_cases hr : ∃ j : ℕ, 1 ≤ j ∧ u = E * (j : Ord)
    · obtain ⟨j, hj, rfl⟩ := hr
      obtain ⟨h1, h2⟩ := D.hroot_nat hR hk1 j hj huk (E * (k : Ord) + a) le_self_add
        ((add_lt_add_iff_left _).2 (ha.trans hc))
      obtain ⟨h1', h2'⟩ := D.hroot_omega hR (B := c) (fun a' ha' => ih a' ha' (ha'.trans hc))
        j hj (D.mul_nat_lt_omega j) (E * ω + a) le_self_add ((add_lt_add_iff_left _).2 ha)
      rcases hk' with rfl | rfl
      · exact iff_of_true h1 h1'
      · exact iff_of_false h2 h2'
    · have hnoK : ¬ rows 1 u (E * (k : Ord) + a) := fun h =>
        hr (D.reacher_eq hR huk le_self_add (D.hYmul_nat u huk)
          (huk.trans (D.mul_nat_lt_omega k)) h)
      have hnoX : ¬ rows 1 u (E * ω + a) := fun h =>
        hr (D.reacher_eq hR (huk.trans (D.mul_nat_lt_omega k)) le_self_add
          (D.hYmul_omega u (huk.trans (D.mul_nat_lt_omega k)))
          (huk.trans (D.mul_nat_lt_omega k)) h)
      rcases hk' with rfl | rfl
      · exact iff_of_false hnoK hnoX
      · exact iff_of_false (fun h => hnoK (rows2_rows1 hR h))
          (fun h => hnoX (rows2_rows1 hR h))

theorem BlockData.roots (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    RnUpperWitness.Roots rows E where
  pos := D.pos
  lim := D.lim
  blk := fun k hk c hc => (D.blocks hR k hk).2 c hc
  top := D.top hR

theorem BlockData.pair (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    rows 2 (E * ω) (E * (ω + 1)) := by
  rw [mul_add_one]
  exact RnUpperWitness.pair_of_roots hR (D.roots hR) D.hm D.lev

end BlockEngine

/-! ### 3. The `+(j + 1)` row-1 reflection theorem (`limit_reach_plus`) -/

/-- If `E'` is an additively principal open wall `> P` reaching `[E', E' + E')` and `X'` is any
root `< ε_(ω^m)` reaching `[X', X' + E')`, then no interior point `X' + d` (`0 < d < E'`)
reaches `X' + E'`. -/
theorem inside_block_top (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m) {E' X' : Ord}
    (hE'ow : OpenWall rows E') (hE'ap : IsPrincipal (· + ·) E') (hPE' : P < E')
    (hE'lev : E' < ε_ (ω ^ (m : Ord))) (hX'lev : X' < ε_ (ω ^ (m : Ord)))
    (hE'reach : ∀ c < E', rows 1 E' (E' + c)) (hX'reach : ∀ c < E', rows 1 X' (X' + c))
    {d : Ord} (hd0 : 0 < d) (hdE' : d < E') :
    ¬ rows 1 (X' + d) (X' + E') := by
  have hE'1 : (1 : Ord) < E' := (Order.one_le_iff_pos.2 P_pos).trans_lt hPE'
  have hE'lim : ∀ o < E', o + 1 < E' := fun _ ho => hE'ap ho hE'1
  have hI : IsoBelow rows E' X' E' :=
    RnUpperWitness.blockIso_lt hR hm hE'lim hE'lev hX'lev hE'reach hX'reach
  intro h
  have hreach_all : ∀ c < E', d ≤ c → rows 1 (E' + d) (E' + c) := by
    intro c hc hdc
    have hXdc : rows 1 (X' + d) (X' + c) :=
      RnUpperWitness.rows1_between' hR ((add_le_add_iff_left _).2 hdc)
        ((add_le_add_iff_left _).2 hc.le) h
    exact (hI.row (Or.inl rfl) hdc hc).2 hXdc
  have hreach_end : rows 1 (E' + d) (E' + E') := by
    refine RnKappaIndex.rows1_closed hR ((add_le_add_iff_left _).2 hdE'.le) fun α hα => ?_
    rcases lt_or_ge α (E' + d) with hlt | hge
    · exact ⟨E' + d, hlt, (add_lt_add_iff_left _).2 hdE', rows_refl hR one_pos (by decide) _⟩
    · have hde := offset_eq (le_self_add.trans hge)
      have hdα : α - E' < E' := by
        have : E' + (α - E') < E' + E' := by rwa [hde]
        exact (add_lt_add_iff_left _).1 this
      have hc1 : α - E' + 1 < E' := hE'lim _ hdα
      have hd_le : d ≤ α - E' + 1 := by
        have : E' + d ≤ E' + (α - E') := by rwa [hde]
        exact ((add_le_add_iff_left _).1 this).trans le_self_add
      refine ⟨E' + (α - E' + 1), ?_, (add_lt_add_iff_left _).2 hc1, hreach_all _ hc1 hd_le⟩
      conv_lhs => rw [← hde]
      exact (add_lt_add_iff_left _).2 (lt_add_one _)
  exact inside_first_block hR hE'ow hE'ap hPE' hE'reach hd0 hdE' hreach_end

/-- Auxiliary: if `j : ℕ` and `Y ≤ z < Y + (j + 1)`, then `z = Y + (r : Ord)` for some `r : ℕ`, `r ≤ j`. -/
theorem eq_add_nat_of_lt_add_succ {Y z : Ord} {j : ℕ}
    (hYz : Y ≤ z) (hz : z < Y + ((j + 1 : ℕ) : Ord)) :
    ∃ r : ℕ, r ≤ j ∧ z = Y + (r : Ord) := by
  have he := offset_eq hYz
  have hd : z - Y < ((j + 1 : ℕ) : Ord) := by
    rw [← he] at hz; exact (add_lt_add_iff_left Y).1 hz
  obtain ⟨r, hr⟩ := lt_omega0.1 (hd.trans (natCast_lt_omega0 (j + 1)))
  have hrle : r ≤ j := by
    rw [hr] at hd
    have : r < j + 1 := by exact_mod_cast hd
    omega
  exact ⟨r, hrle, by rw [← hr, he]⟩

/-- **General `+(j + 1)` row-1 reflection theorem.**
Given `BlockData rows E m` (with `E` multiplicatively principal), `rows 1 (E * ω) (E * (ω + 1) + j)`,
and cofinal `E' < E` realizing `rows 2 (E' * ω) (E' * (ω + 1))` and
`rows 1 (E' * ω) (E' * (ω + 1) + j)`, we conclude `rows 1 (E * ω) (E * (ω + 1) + (j + 1))`. -/
theorem limit_reach_plus (hR : presents (· ≤ 2) false rows) {E : Ord} {m : ℕ}
    (D : BlockData rows E m) (hEmul : IsPrincipal (· * ·) E) {j : ℕ}
    (hj_self : rows 1 (E * ω) (E * (ω + 1) + (j : Ord)))
    (hcof : ∀ c < E, ∃ E', c < E' ∧ E' < E ∧ OpenWall rows E' ∧ IsPrincipal (· + ·) E' ∧
      P < E' ∧ (∀ d < E', rows 1 E' (E' + d)) ∧ (∀ d < E', rows 1 (E' * ω) (E' * ω + d)) ∧
      rows 2 (E' * ω) (E' * (ω + 1)) ∧ rows 1 (E' * ω) (E' * (ω + 1) + (j : Ord))) :
    rows 1 (E * ω) (E * (ω + 1) + ((j + 1 : ℕ) : Ord)) := by
  set X := E * ω with hX_def
  set Y := E * (ω + 1) with hY_def
  have hYE : Y = X + E := mul_add_one E ω
  have hX0 : 0 < X := zero_lt_one.trans D.one_lt_mul_omega
  have hXtop : ∀ d < E, rows 1 X (X + d) := D.top hR
  have h2XY : rows 2 X Y := D.pair hR
  have hXltY : X < Y := by rw [hYE]; exact lt_add_pos X D.pos
  have hXleYj1 : X ≤ Y + ((j + 1 : ℕ) : Ord) := hXltY.le.trans le_self_add
  -- `Y` is the least proper `rows 2`-target of `X`, so `¬ rows 1 Y (Y + 1)`.
  have hno2_X_mid : ∀ z, X < z → z < Y → ¬ rows 2 X z := by
    intro z hXz hzY
    have he := offset_eq hXz.le
    set d := z - X
    have hd0 : 0 < d := by
      have : X + 0 < X + d := by simpa [he] using hXz
      exact (add_lt_add_iff_left X).1 this
    have hdE : d < E := by
      rw [hYE, ← he] at hzY; exact (add_lt_add_iff_left X).1 hzY
    rw [← he]
    exact (RnUpperWitness.zero_atoms_of_reach hR D.hm D.lev (B := d)
      (by rw [add_assoc]; exact hXtop _ (RnUpperWitness.add_nat_lt D.lim hdE m)) le_rfl).2.not.2
      hd0.ne'
  have hnot1_Y_succ : ¬ rows 1 Y (Y + 1) :=
    not_rows1_succ_of_least_rowTwo hR hXltY h2XY hno2_X_mid
  -- Unfold `rows 1 X (Y + (j + 1))`
  rw [hR.2 1 one_pos (show (1 : ℕ) ≤ 2 by decide)]
  refine ⟨hXleYj1, ?_⟩
  intro blocks hlen n p hs v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m_var], _ =>
    constructor
    · rintro ⟨a, ha, hn⟩
      exact ⟨a, fun t => (ha t).trans_le hXleYj1, hn⟩
    · rintro ⟨a, ha, hn⟩
      -- 1. Pick `K ≥ 1` above all low points `< X`
      let S_low : Finset Ord :=
        (Finset.univ.image a).filter (· < X) ∪ (Finset.range n).image v
      have hS_low : ∀ z ∈ S_low, z < X := by
        intro z hz
        rcases Finset.mem_union.1 hz with hz | hz
        · exact (Finset.mem_filter.1 hz).2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
          exact hv i (Finset.mem_range.1 hi)
      have hγ : S_low.sup id < X := (Finset.sup_lt_iff hX0).2 hS_low
      obtain ⟨K0, hK0⟩ := D.exists_block_above hγ
      set K := K0 + 1 with hK_def
      have hK1 : 1 ≤ K := by omega
      -- 2. Pick `c < E` above all middle offsets `a t - X` for `X ≤ a t < Y`
      let S_mid : Finset Ord :=
        ((Finset.univ.image a).filter fun z => X ≤ z ∧ z < Y).image (fun z => z - X)
      have hS_mid : ∀ d ∈ S_mid, d < E := by
        intro d hd
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hd
        obtain ⟨_, hXz, hzY⟩ := Finset.mem_filter.1 hz
        rw [hYE] at hzY
        exact sub_lt_of_lt_add' hXz hzY
      have hc_lt : S_mid.sup id < E := (Finset.sup_lt_iff D.pos).2 hS_mid
      -- 3. Obtain `E' < E` above `S_mid.sup id`
      obtain ⟨E', hcE', hE'E, hE'ow, hE'ap, hPE', hE'reach, hE'top, h2E', h1E'j⟩ :=
        hcof (S_mid.sup id) hc_lt
      have hE'1 : (1 : Ord) < E' := (Order.one_le_iff_pos.2 P_pos).trans_lt hPE'
      have hE'0 : 0 < E' := zero_lt_one.trans hE'1
      have hE'lim : ∀ o < E', o + 1 < E' := fun _ ho => hE'ap ho hE'1
      -- 4. Show `E' * (ω + 1) + j + m < E` (using multiplicative principality of `E`)
      have hω1_lt_E : ω + 1 < E := by
        have hP_ge : ω + 1 < P := by
          rw [P_eq']
          have hω : ω < ε₀ := omega0_lt_epsilon 0
          have h1 : (1 : Ord) < ε₀ := one_lt_omega0.trans hω
          have hε : ε₀ < wT + eT := by
            show ε₀ < ε₀ * ω + ε₀
            exact (Ordinal.le_mul_left ε₀ omega0_pos).trans_lt (lt_add_pos _ (epsilon_pos 0))
          exact (isPrincipal_add_omega0_opow (ε₀) (by rw [omega0_opow_epsilon]; exact hω)
            (by rw [omega0_opow_epsilon]; exact h1)).trans (by rw [omega0_opow_epsilon]; exact hε)
        exact hP_ge.trans D.gtP
      have hE'top_lt_E : E' * (ω + 1) < E := hEmul hE'E hω1_lt_E
      have hE'end_lt_E : E' * (ω + 1) + ((j + m : ℕ) : Ord) < E := by
        have hmE : ((j + m : ℕ) : Ord) < E := by
          simpa using RnUpperWitness.add_nat_lt D.lim D.pos (j + m)
        exact D.ap hE'top_lt_E hmE
      -- 5. Shift `(E' * ω, E' * (ω + 1) + j)` into block `K` (`E * K`)
      set X' := E * (K : Ord) + E' * ω with hX'_def
      set Y' := E * (K : Ord) + E' * (ω + 1) with hY'_def
      have hY'E' : Y' = X' + E' := by rw [hY'_def, hX'_def, mul_add_one, add_assoc]
      have hK_lt_X' : E * (K : Ord) < X' := lt_add_pos _ (mul_pos hE'0 omega0_pos)
      have hX'_lt_Y' : X' < Y' := by rw [hY'E']; exact lt_add_pos _ hE'0
      have hY'j_lt_K1 : Y' + ((j + m : ℕ) : Ord) < E * ((K + 1 : ℕ) : Ord) := by
        rw [hY'_def, add_assoc]
        have hK1_eq : E * ((K + 1 : ℕ) : Ord) = E * (K : Ord) + E := by
          rw [Nat.cast_succ, mul_add_one]
        rw [hK1_eq]
        exact (add_lt_add_iff_left _).2 hE'end_lt_E
      have hY'j_lt_X : Y' + ((j + m : ℕ) : Ord) < X :=
        hY'j_lt_K1.trans (D.mul_nat_lt_omega (K + 1))
      have hX'_lt_lev : X' < ε_ (ω ^ (m : Ord)) :=
        (hX'_lt_Y'.trans (le_self_add.trans_lt hY'j_lt_X)).trans D.lev
      have hE'_lt_lev : E' < ε_ (ω ^ (m : Ord)) :=
        hE'E.trans ((D.le_mul_nat le_rfl |>.trans_lt (D.mul_nat_lt_omega 1)).trans D.lev)
      -- Translation from `[P + 1, E)` to `[E, E * 2)` then `blockIso_lt` to `[E * K, E * (K + 1))`
      have hI_KE : IsoBelow rows (E * (K : Ord)) E E :=
        RnUpperWitness.blockIso_lt hR D.hm D.lim
          ((D.mul_nat_lt_omega K).trans D.lev)
          ((D.le_mul_nat le_rfl |>.trans_lt (D.mul_nat_lt_omega 1)).trans D.lev)
          (D.blocks hR K hK1).2 D.reach
      have hshift_row : ∀ {x x' : Ord}, P + 1 ≤ x → x ≤ x' → x' < E →
          ∀ {k : ℕ}, (k = 1 ∨ k = 2) →
          (rows k (E * (K : Ord) + x) (E * (K : Ord) + x') ↔ rows k x x') := by
        intro x x' hx hxx' hx'E k hk
        have h1 := hI_KE.row hk hxx' hx'E
        have hreach_E : ∀ z, E ≤ z → z < E + x' → rows 1 E z := by
          intro z hz hz'
          have hd := offset_eq hz
          rw [← hd] at hz' ⊢
          exact D.reach _ (((add_lt_add_iff_left E).1 hz').trans hx'E)
        have h2 := translate hR D.ow D.ap D.one_lt D.gtP hx hxx' hreach_E hk
        exact h1.trans h2
      have hP1_le_E'w : P + 1 ≤ E' * ω :=
        (Order.add_one_le_of_lt hPE').trans (Ordinal.le_mul_left E' omega0_pos)
      have hX'top : ∀ d < E', rows 1 X' (X' + d) := by
        intro d hd
        have hlt : E' * ω + d < E := by
          have : E' * ω + d < E' * (ω + 1) := by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 hd
          exact this.trans hE'top_lt_E
        rw [hX'_def, add_assoc, hshift_row hP1_le_E'w le_self_add hlt (Or.inl rfl)]
        exact hE'top d hd
      have h2X'Y' : rows 2 X' Y' := by
        rw [hX'_def, hY'_def,
          hshift_row hP1_le_E'w (mul_le_mul_right le_self_add E') hE'top_lt_E (Or.inr rfl)]
        exact h2E'
      have h1X'Y'j : rows 1 X' (Y' + (j : Ord)) := by
        have hlt : E' * (ω + 1) + (j : Ord) < E :=
          ((add_le_add_iff_left (E' * (ω + 1))).2 (by exact_mod_cast Nat.le_add_right j m)).trans_lt hE'end_lt_E
        rw [hX'_def, hY'_def, add_assoc,
          hshift_row hP1_le_E'w ((mul_le_mul_right le_self_add E').trans le_self_add) hlt (Or.inl rfl)]
        exact h1E'j
      -- `Y'` is the least proper `rows 2`-target of `X'`, so `¬ rows 1 Y' (Y' + 1)`
      have hno2_X'_mid : ∀ z, X' < z → z < Y' → ¬ rows 2 X' z := by
        intro z hX'z hzY'
        have he := offset_eq hX'z.le
        set d := z - X'
        have hd0 : 0 < d := by
          have : X' + 0 < X' + d := by simpa [he] using hX'z
          exact (add_lt_add_iff_left X').1 this
        have hdE' : d < E' := by
          rw [hY'E', ← he] at hzY'; exact (add_lt_add_iff_left X').1 hzY'
        rw [← he]
        exact (RnUpperWitness.zero_atoms_of_reach hR D.hm hX'_lt_lev (B := d)
          (by rw [add_assoc]; exact hX'top _ (RnUpperWitness.add_nat_lt hE'lim hdE' m)) le_rfl).2.not.2
          hd0.ne'
      have hnot1_Y'_succ : ¬ rows 1 Y' (Y' + 1) :=
        not_rows1_succ_of_least_rowTwo hR hX'_lt_Y' h2X'Y' hno2_X'_mid
      -- Block isomorphism `[X', X' + E') ≅ [X, X + E')`
      have hI_X'X : IsoBelow rows X' X E' :=
        RnUpperWitness.blockIso_lt hR D.hm hE'lim hX'_lt_lev D.lev hX'top
          (fun d hd => hXtop d (hd.trans hE'E))
      -- Interior points `X + d`, `X' + d` (`0 < d < E'`) do not reach `Y`, `Y'`
      have hno1_mid_Y : ∀ d, 0 < d → d < E' → ¬ rows 1 (X + d) Y := by
        intro d hd0 hdE' h
        have h1 := RnUpperWitness.rows1_between' hR ((add_le_add_iff_left X).2 hdE'.le)
          (by rw [hYE]; exact (add_le_add_iff_left X).2 hE'E.le) h
        exact inside_block_top hR D.hm hE'ow hE'ap hPE' hE'_lt_lev D.lev hE'reach
          (fun c hc => hXtop c (hc.trans hE'E)) hd0 hdE' h1
      have hno1_mid_Y' : ∀ d, 0 < d → d < E' → ¬ rows 1 (X' + d) Y' := by
        intro d hd0 hdE' h
        rw [hY'E'] at h
        exact inside_block_top hR D.hm hE'ow hE'ap hPE' hE'_lt_lev hX'_lt_lev hE'reach hX'top
          hd0 hdE' h
      -- 6. Define the copy map `Ψ`
      let Ψ : Ord → Ord := fun z =>
        if z < X then z else if z < Y then X' + (z - X) else Y' + (z - Y)
      have hΨ_lt : ∀ z, z < Y + ((j + 1 : ℕ) : Ord) →
          (z < X → z < E * (K : Ord)) → (X ≤ z → z < Y → z - X < E') → Ψ z < X := by
        intro z hz hlow hmid
        by_cases h1 : z < X
        · simp only [Ψ, if_pos h1]; exact h1
        · by_cases h2 : z < Y
          · simp only [Ψ, if_neg h1, if_pos h2]
            have := hmid (not_lt.1 h1) h2
            calc X' + (z - X) < X' + E' := (add_lt_add_iff_left X').2 this
              _ = Y' := hY'E'.symm
              _ < X := le_self_add.trans_lt hY'j_lt_X
          · simp only [Ψ, if_neg h1, if_neg h2]
            obtain ⟨r, hrle, hr⟩ := eq_add_nat_of_lt_add_succ (not_lt.1 h2) hz
            have hsub : z - Y = (r : Ord) := by rw [hr]; simp
            rw [hsub]
            calc Y' + (r : Ord) ≤ Y' + ((j + m : ℕ) : Ord) :=
                  (add_le_add_iff_left Y').2 (by exact_mod_cast (hrle.trans (Nat.le_add_right j m)))
              _ < X := hY'j_lt_X
      -- 7. Build the shifted tuple and prove `SameType`
      let u : ℕ → Ord := fun i => if h : i < m_var then a ⟨i, h⟩ else v (i - m_var)
      have hu_class : ∀ i < m_var + n,
          u i < E * (K : Ord) ∨ (X ≤ u i ∧ u i < X + E') ∨
            (∃ r : ℕ, r ≤ j ∧ u i = Y + (r : Ord)) := by
        intro i hi
        by_cases him : i < m_var
        · simp only [u, dif_pos him]
          by_cases h1 : a ⟨i, him⟩ < X
          · left
            have hmem : a ⟨i, him⟩ ∈ S_low := Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h1⟩)
            exact (Finset.le_sup (f := id) hmem).trans_lt hK0
          · by_cases h2 : a ⟨i, him⟩ < Y
            · right; left
              have hmem : a ⟨i, him⟩ - X ∈ S_mid := Finset.mem_image.2
                ⟨a ⟨i, him⟩, Finset.mem_filter.2
                  ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), not_lt.1 h1, h2⟩, rfl⟩
              have hd : a ⟨i, him⟩ - X < E' := (Finset.le_sup (f := id) hmem).trans_lt hcE'
              exact ⟨not_lt.1 h1, by rw [← offset_eq (not_lt.1 h1)]; exact (add_lt_add_iff_left X).2 hd⟩
            · right; right
              exact eq_add_nat_of_lt_add_succ (not_lt.1 h2) (ha ⟨i, him⟩)
        · simp only [u, dif_neg him]
          left
          have hmem : v (i - m_var) ∈ S_low := Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
          exact (Finset.le_sup (f := id) hmem).trans_lt hK0
      -- Helper: low-to-high row-1 and row-2 characterization
      have hK_reach_Y'j : rows 1 (E * (K : Ord)) (Y' + (j : Ord)) := by
        have hlt : E' * (ω + 1) + (j : Ord) < E :=
          ((add_le_add_iff_left (E' * (ω + 1))).2 (by exact_mod_cast Nat.le_add_right j m)).trans_lt hE'end_lt_E
        simpa [hY'_def, add_assoc] using (D.blocks hR K hK1).2 _ hlt
      have hK_reach_Yj : rows 1 (E * (K : Ord)) (Y + (j : Ord)) :=
        RnUpperWitness.rows1_trans' hR (D.chain_omega hR hK1) hj_self
      have hK_reach_Y'jm : rows 1 (E * (K : Ord)) (Y' + ((j + m : ℕ) : Ord)) := by
        simpa [hY'_def, add_assoc] using (D.blocks hR K hK1).2 _ hE'end_lt_E
      -- Prove `SameType rows (m_var + n) u (fun i => Ψ (u i))`
      have hT : SameType rows (m_var + n) u (fun i => Ψ (u i)) := by
        apply sameType_of_rows
        intro i hi j_idx hj_idx
        have hci := hu_class i hi
        have hcj := hu_class j_idx hj_idx
        -- Compute `Ψ` on each of the 3 classes
        have hΨ_L : ∀ z, z < E * (K : Ord) → Ψ z = z := fun z hz =>
          if_pos (hz.trans (D.mul_nat_lt_omega K))
        have hΨ_M : ∀ z, X ≤ z → z < X + E' → Ψ z = X' + (z - X) := fun z h1 h2 => by
          have hzY : z < Y := h2.trans (by rw [hYE]; exact (add_lt_add_iff_left X).2 hE'E)
          simp only [Ψ, if_neg (not_lt.2 h1), if_pos hzY]
        have hΨ_T : ∀ (r : ℕ), Ψ (Y + (r : Ord)) = Y' + (r : Ord) := fun r => by
          have h1 : ¬ Y + (r : Ord) < X := not_lt.2 (hXltY.le.trans le_self_add)
          have h2 : ¬ Y + (r : Ord) < Y := not_lt.2 le_self_add
          simp only [Ψ, if_neg h1, if_neg h2, Ordinal.add_sub_cancel]
        -- Case split on (class i, class j_idx)
        rcases hci with hiL | ⟨hiM1, hiM2⟩ | ⟨ri, hri, hiT⟩ <;>
        rcases hcj with hjL | ⟨hjM1, hjM2⟩ | ⟨rj, hrj, hjT⟩
        · -- L × L
          rw [hΨ_L _ hiL, hΨ_L _ hjL]
          exact ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
        · -- L × M
          rw [hΨ_L _ hiL, hΨ_M _ hjM1 hjM2]
          set d := u j_idx - X
          have hdE' : d < E' := sub_lt_of_lt_add' hjM1 hjM2
          have hej : X + d = u j_idx := offset_eq hjM1
          have hlt1 : u i < u j_idx := (hiL.trans (D.mul_nat_lt_omega K)).trans_le hjM1
          have hlt2 : u i < X' + d := (hiL.trans hK_lt_X').trans_le le_self_add
          refine ⟨iff_of_true hlt1.le hlt2.le, fun k hk => ?_⟩
          rcases hk with rfl | rfl
          · have h1X : rows 1 (u i) (u j_idx) ↔ rows 1 (u i) (E * (K : Ord)) :=
              ⟨fun h => RnUpperWitness.rows1_between' hR hiL.le
                ((D.mul_nat_lt_omega K).le.trans hjM1) h,
               fun h => RnUpperWitness.rows1_trans' hR h (RnUpperWitness.rows1_trans' hR
                (D.chain_omega hR hK1) (by rw [← hej]; exact hXtop d (hdE'.trans hE'E)))⟩
            have h1X' : rows 1 (u i) (X' + d) ↔ rows 1 (u i) (E * (K : Ord)) :=
              ⟨fun h => RnUpperWitness.rows1_between' hR hiL.le (hK_lt_X'.le.trans le_self_add) h,
               fun h => RnUpperWitness.rows1_trans' hR h (RnUpperWitness.rows1_between' hR
                (hK_lt_X'.le.trans le_self_add)
                (by
                  calc X' + d ≤ X' + E' := (add_le_add_iff_left X').2 hdE'.le
                    _ = Y' := hY'E'.symm
                    _ ≤ Y' + (j : Ord) := le_self_add) hK_reach_Y'j)⟩
            exact h1X.trans h1X'.symm
          · have hnoX : ¬ rows 2 (u i) (u j_idx) := by
              rw [← hej]
              exact (RnUpperWitness.root_atoms hR D.hm D.lev
                (by rw [add_assoc]; exact hXtop _ (RnUpperWitness.add_nat_lt D.lim (hdE'.trans hE'E) m))
                (hiL.trans (D.mul_nat_lt_omega K))).2
            have hnoX' : ¬ rows 2 (u i) (X' + d) :=
              (RnUpperWitness.root_atoms hR D.hm hX'_lt_lev
                (by rw [add_assoc]; exact hX'top _ (RnUpperWitness.add_nat_lt hE'lim hdE' m))
                (hiL.trans hK_lt_X')).2
            exact iff_of_false hnoX hnoX'
        · -- L × T
          rw [hΨ_L _ hiL, hjT, hΨ_T rj]
          have hlt1 : u i < Y + (rj : Ord) :=
            ((hiL.trans (D.mul_nat_lt_omega K)).trans hXltY).trans_le le_self_add
          have hlt2 : u i < Y' + (rj : Ord) := (hiL.trans (hK_lt_X'.trans hX'_lt_Y')).trans_le le_self_add
          refine ⟨iff_of_true hlt1.le hlt2.le, fun k hk => ?_⟩
          rcases hk with rfl | rfl
          · have h1Y : rows 1 (u i) (Y + (rj : Ord)) ↔ rows 1 (u i) (E * (K : Ord)) :=
              ⟨fun h => RnUpperWitness.rows1_between' hR hiL.le
                (((D.mul_nat_lt_omega K).le.trans hXltY.le).trans le_self_add) h,
               fun h => RnUpperWitness.rows1_trans' hR h (RnUpperWitness.rows1_between' hR
                (((D.mul_nat_lt_omega K).le.trans hXltY.le).trans le_self_add)
                ((add_le_add_iff_left Y).2 (by exact_mod_cast hrj)) hK_reach_Yj)⟩
            have h1Y' : rows 1 (u i) (Y' + (rj : Ord)) ↔ rows 1 (u i) (E * (K : Ord)) :=
              ⟨fun h => RnUpperWitness.rows1_between' hR hiL.le
                ((hK_lt_X'.le.trans hX'_lt_Y'.le).trans le_self_add) h,
               fun h => RnUpperWitness.rows1_trans' hR h (RnUpperWitness.rows1_between' hR
                ((hK_lt_X'.le.trans hX'_lt_Y'.le).trans le_self_add)
                ((add_le_add_iff_left Y').2 (by exact_mod_cast hrj)) hK_reach_Y'j)⟩
            exact h1Y.trans h1Y'.symm
          · have hnoY : ¬ rows 2 (u i) (Y + (rj : Ord)) := by
              cases rj with
              | zero =>
                simp only [Nat.cast_zero, add_zero]
                intro h2
                have h2uX := rows2_left_cancel hR (hiL.trans (D.mul_nat_lt_omega K)).le hXltY.le h2 h2XY
                exact (RnUpperWitness.root_atoms hR D.hm D.lev (o := 0)
                  (by rw [add_zero]; exact hXtop _ (by simpa using RnUpperWitness.add_nat_lt D.lim D.pos m))
                  (hiL.trans (D.mul_nat_lt_omega K))).2 (by simpa using h2uX)
              | succ rj' =>
                rw [Nat.cast_succ, ← add_assoc]
                exact not_rows2_succ_right hR
                  ((((hiL.trans (D.mul_nat_lt_omega K)).trans hXltY).trans_le le_self_add).trans (lt_add_one _))
            have hnoY' : ¬ rows 2 (u i) (Y' + (rj : Ord)) := by
              have hKlev : E * (K : Ord) < ε_ (ω ^ (m : Ord)) :=
                (D.mul_nat_lt_omega K).trans D.lev
              have hK_o : E * (K : Ord) + (E' * (ω + 1) + (rj : Ord)) = Y' + (rj : Ord) := by
                rw [hY'_def, add_assoc]
              rw [← hK_o]
              refine (RnUpperWitness.root_atoms hR D.hm hKlev ?_ hiL).2
              rw [hK_o, add_assoc]
              refine RnUpperWitness.rows1_between' hR
                ((hK_lt_X'.le.trans hX'_lt_Y'.le).trans le_self_add) ?_ hK_reach_Y'jm
              rw [Nat.cast_add]
              exact (add_le_add_iff_left Y').2 (add_le_add (by exact_mod_cast hrj) le_rfl)
            exact iff_of_false hnoY hnoY'
        · -- M × L
          rw [hΨ_M _ hiM1 hiM2, hΨ_L _ hjL]
          have hgt1 : u j_idx < u i := (hjL.trans (D.mul_nat_lt_omega K)).trans_le hiM1
          have hgt2 : u j_idx < X' + (u i - X) := (hjL.trans hK_lt_X').trans_le le_self_add
          refine ⟨iff_of_false (not_le.2 hgt1) (not_le.2 hgt2), fun k hk => ?_⟩
          exact iff_of_false (fun h => not_le.2 hgt1 (rows_le hR (by omega) h))
            (fun h => not_le.2 hgt2 (rows_le hR (by omega) h))
        · -- M × M
          rw [hΨ_M _ hiM1 hiM2, hΨ_M _ hjM1 hjM2]
          have ei := offset_eq hiM1
          have ej := offset_eq hjM1
          have hdj : u j_idx - X < E' := sub_lt_of_lt_add' hjM1 hjM2
          have hle_iff : u i ≤ u j_idx ↔ X' + (u i - X) ≤ X' + (u j_idx - X) := by
            rw [add_le_add_iff_left X']
            conv_lhs => rw [← ei, ← ej]
            exact add_le_add_iff_left X
          refine ⟨hle_iff, fun k hk => ?_⟩
          by_cases hle : u i - X ≤ u j_idx - X
          · exact ((hI_X'X.row hk hle hdj).trans (by rw [ei, ej])).symm
          · have hle' : ¬ u i ≤ u j_idx := fun h => hle (by
              rw [← add_le_add_iff_left X, ei, ej]; exact h)
            exact iff_of_false (fun h => hle' (rows_le hR (by omega) h))
              (fun h => hle' (hle_iff.2 (rows_le hR (by omega) h)))
        · -- M × T
          rw [hΨ_M _ hiM1 hiM2, hjT, hΨ_T rj]
          set d := u i - X
          have hdE' : d < E' := sub_lt_of_lt_add' hiM1 hiM2
          have hei : X + d = u i := offset_eq hiM1
          have hlt1 : u i < Y + (rj : Ord) :=
            (hiM2.trans (by rw [hYE]; exact (add_lt_add_iff_left X).2 hE'E)).trans_le le_self_add
          have hlt2 : X' + d < Y' + (rj : Ord) :=
            ((add_lt_add_iff_left X').2 hdE' |>.trans_eq hY'E'.symm).trans_le le_self_add
          refine ⟨iff_of_true hlt1.le hlt2.le, fun k hk => ?_⟩
          rcases eq_zero_or_pos d with hd0 | hd0
          · -- `u i = X`, `Ψ (u i) = X'`
            have hui : u i = X := by rw [← hei, hd0, add_zero]
            rw [hui, hd0, add_zero]
            rcases hk with rfl | rfl
            · have h1X : rows 1 X (Y + (rj : Ord)) :=
                RnUpperWitness.rows1_between' hR (hXltY.le.trans le_self_add)
                  ((add_le_add_iff_left Y).2 (by exact_mod_cast hrj)) hj_self
              have h1X' : rows 1 X' (Y' + (rj : Ord)) :=
                RnUpperWitness.rows1_between' hR (hX'_lt_Y'.le.trans le_self_add)
                  ((add_le_add_iff_left Y').2 (by exact_mod_cast hrj)) h1X'Y'j
              exact iff_of_true h1X h1X'
            · cases rj with
              | zero =>
                simp only [Nat.cast_zero, add_zero]
                exact iff_of_true h2XY h2X'Y'
              | succ rj' =>
                rw [Nat.cast_succ, ← add_assoc, ← add_assoc]
                have hno1 : ¬ rows 2 X (Y + (rj' : Ord) + 1) :=
                  not_rows2_succ_right hR ((hXltY.trans_le le_self_add).trans (lt_add_one _))
                have hno2 : ¬ rows 2 X' (Y' + (rj' : Ord) + 1) :=
                  not_rows2_succ_right hR ((hX'_lt_Y'.trans_le le_self_add).trans (lt_add_one _))
                exact iff_of_false hno1 hno2
          · -- `0 < d < E'`
            have hno1X : ¬ rows 1 (u i) (Y + (rj : Ord)) := fun h =>
              hno1_mid_Y d hd0 hdE' (by
                rw [hei]
                exact RnUpperWitness.rows1_between' hR
                  (hiM2.le.trans (by rw [hYE]; exact (add_le_add_iff_left X).2 hE'E.le)) le_self_add h)
            have hno1X' : ¬ rows 1 (X' + d) (Y' + (rj : Ord)) := fun h =>
              hno1_mid_Y' d hd0 hdE' (RnUpperWitness.rows1_between' hR
                (by rw [hY'E']; exact (add_le_add_iff_left X').2 hdE'.le) le_self_add h)
            rcases hk with rfl | rfl
            · exact iff_of_false hno1X hno1X'
            · exact iff_of_false (fun h => hno1X (rows2_rows1 hR h))
                (fun h => hno1X' (rows2_rows1 hR h))
        · -- T × L
          rw [hiT, hΨ_T ri, hΨ_L _ hjL]
          have hgt1 : u j_idx < Y + (ri : Ord) :=
            ((hjL.trans (D.mul_nat_lt_omega K)).trans hXltY).trans_le le_self_add
          have hgt2 : u j_idx < Y' + (ri : Ord) :=
            (hjL.trans (hK_lt_X'.trans hX'_lt_Y')).trans_le le_self_add
          refine ⟨iff_of_false (not_le.2 hgt1) (not_le.2 hgt2), fun k hk => ?_⟩
          exact iff_of_false (fun h => not_le.2 hgt1 (rows_le hR (by omega) h))
            (fun h => not_le.2 hgt2 (rows_le hR (by omega) h))
        · -- T × M
          rw [hiT, hΨ_T ri, hΨ_M _ hjM1 hjM2]
          have hdj : u j_idx - X < E' := sub_lt_of_lt_add' hjM1 hjM2
          have hgt1 : u j_idx < Y + (ri : Ord) :=
            (hjM2.trans (by rw [hYE]; exact (add_lt_add_iff_left X).2 hE'E)).trans_le le_self_add
          have hgt2 : X' + (u j_idx - X) < Y' + (ri : Ord) :=
            ((add_lt_add_iff_left X').2 hdj |>.trans_eq hY'E'.symm).trans_le le_self_add
          refine ⟨iff_of_false (not_le.2 hgt1) (not_le.2 hgt2), fun k hk => ?_⟩
          exact iff_of_false (fun h => not_le.2 hgt1 (rows_le hR (by omega) h))
            (fun h => not_le.2 hgt2 (rows_le hR (by omega) h))
        · -- T × T
          rw [hiT, hjT, hΨ_T ri, hΨ_T rj]
          have hle_iff : Y + (ri : Ord) ≤ Y + (rj : Ord) ↔ Y' + (ri : Ord) ≤ Y' + (rj : Ord) := by
            rw [add_le_add_iff_left Y, add_le_add_iff_left Y']
          refine ⟨hle_iff, fun k hk => ?_⟩
          rcases lt_trichotomy ri rj with hlt | rfl | hgt
          · have hno1Y : ¬ rows 1 (Y + (ri : Ord)) (Y + (rj : Ord)) := by
              cases ri with
              | zero =>
                simp only [Nat.cast_zero, add_zero]
                intro h
                exact hnot1_Y_succ (RnUpperWitness.rows1_between' hR le_self_add
                  ((add_le_add_iff_left Y).2 (by exact_mod_cast hlt)) h)
              | succ ri' =>
                rw [Nat.cast_succ, ← add_assoc]
                exact not_rows1_succ hR (by
                  rw [add_assoc, ← Nat.cast_succ]
                  exact (add_lt_add_iff_left Y).2 (by exact_mod_cast hlt))
            have hno1Y' : ¬ rows 1 (Y' + (ri : Ord)) (Y' + (rj : Ord)) := by
              cases ri with
              | zero =>
                simp only [Nat.cast_zero, add_zero]
                intro h
                exact hnot1_Y'_succ (RnUpperWitness.rows1_between' hR le_self_add
                  ((add_le_add_iff_left Y').2 (by exact_mod_cast hlt)) h)
              | succ ri' =>
                rw [Nat.cast_succ, ← add_assoc]
                exact not_rows1_succ hR (by
                  rw [add_assoc, ← Nat.cast_succ]
                  exact (add_lt_add_iff_left Y').2 (by exact_mod_cast hlt))
            rcases hk with rfl | rfl
            · exact iff_of_false hno1Y hno1Y'
            · exact iff_of_false (fun h => hno1Y (rows2_rows1 hR h))
                (fun h => hno1Y' (rows2_rows1 hR h))
          · rcases hk with rfl | rfl
            · exact iff_of_true (rows_refl hR one_pos (by decide) _)
                (rows_refl hR one_pos (by decide) _)
            · exact iff_of_true (rows_refl hR two_pos le_rfl _)
                (rows_refl hR two_pos le_rfl _)
          · have hgt1 : Y + (rj : Ord) < Y + (ri : Ord) :=
              (add_lt_add_iff_left Y).2 (by exact_mod_cast hgt)
            have hgt2 : Y' + (rj : Ord) < Y' + (ri : Ord) :=
              (add_lt_add_iff_left Y').2 (by exact_mod_cast hgt)
            exact iff_of_false (fun h => not_le.2 hgt1 (rows_le hR (by omega) h))
              (fun h => not_le.2 hgt2 (rows_le hR (by omega) h))
      -- Finish `Σ₁` reflection using `hT`
      refine ⟨fun t => Ψ (a t), fun t => hΨ_lt (a t) (ha t) ?_ ?_, ?_⟩
      · intro hlt
        have hmem : a t ∈ S_low := Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hlt⟩)
        exact (Finset.le_sup (f := id) hmem).trans_lt hK0
      · intro h1 h2
        have hmem : a t - X ∈ S_mid := Finset.mem_image.2
          ⟨a t, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h1, h2⟩, rfl⟩
        exact (Finset.le_sup (f := id) hmem).trans_lt hcE'
      · intro hp
        apply hn
        have hs' : p.inScope (m_var + n) := by simpa using hs
        refine (eval_congr hR p _ _ _ hs' hT).2 ?_
        refine (eval_congr_eq hR p hs' fun i hi => ?_).1 hp
        by_cases him : i < m_var
        · simp only [u, dif_pos him]
        · simp only [u, dif_neg him]
          have hvi : v (i - m_var) < X := hv _ (by omega)
          simp only [Ψ, if_pos hvi]
  | _ :: _ :: _, hl => exact absurd hl (by simp)


/-! ### 4. Ordinal arithmetic, `idx` surjectivity, and `IsoBelow (X + 1) 1 E` -/

theorem eps_ap (α : Ord) : IsPrincipal (· + ·) (ε_ α) := by
  have hp := isPrincipal_add_omega0_opow (ε_ α)
  rwa [omega0_opow_epsilon] at hp

theorem one_lt_eps (α : Ord) : (1 : Ord) < ε_ α := by
  simpa using natCast_lt_epsilon 1 α

theorem eps_mul_principal (α : Ord) : IsPrincipal (· * ·) (ε_ α) := by
  intro a b ha hb
  have ha1 : a + 1 < ε_ α := RnSigmaOmegaOmega.add_one_lt_epsilon ha
  have hb1 : b + 1 < ε_ α := RnSigmaOmegaOmega.add_one_lt_epsilon hb
  have ha' : a < ω ^ (a + 1) :=
    (right_le_opow a one_lt_omega0).trans_lt
      ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one a))
  have hb' : b < ω ^ (b + 1) :=
    (right_le_opow b one_lt_omega0).trans_lt
      ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one b))
  have h1 : a * b < ω ^ (a + 1) * ω ^ (b + 1) := by
    calc a * b ≤ ω ^ (a + 1) * b := mul_le_mul' ha'.le le_rfl
      _ < ω ^ (a + 1) * ω ^ (b + 1) :=
          (mul_lt_mul_iff_of_pos_left (opow_pos _ omega0_pos)).2 hb'
  rw [← opow_add] at h1
  exact h1.trans (by
    have := (opow_lt_opow_iff_right one_lt_omega0).2 (eps_ap α ha1 hb1)
    rwa [omega0_opow_epsilon] at this)

theorem P_lt_eps {α : Ord} (hα : 0 < α) : P < ε_ α :=
  P_lt_eps_one.trans_le ((veblen_right_strictMono 1).monotone (Order.one_le_iff_pos.2 hα))

theorem eps_mul_omega_lt_eps_pow {α : Ord} {m : ℕ} (hm : α < ω ^ (m : Ord)) :
    ε_ α * ω < ε_ (ω ^ (m : Ord)) :=
  eps_mul_principal (ω ^ (m : Ord)) ((veblen_right_strictMono 1) hm) (omega0_lt_epsilon _)

theorem eps_mul_omega_add_one_lt_eps_succ (α : Ord) :
    ε_ α * (ω + 1) < ε_ (α + 1) := by
  have h1 : ε_ α < ε_ (α + 1) := (veblen_right_strictMono 1) (lt_add_one α)
  have h2 : ω + 1 < ε_ (α + 1) :=
    RnSigmaOmegaOmega.add_one_lt_epsilon (omega0_lt_epsilon _)
  exact eps_mul_principal (α + 1) h1 h2

theorem exists_pow_gt {α : Ord} (hα : α < ω ^ ω) : ∃ m : ℕ, 1 ≤ m ∧ α < ω ^ (m : Ord) := by
  obtain ⟨β, hβ, hαβ⟩ :=
    ((isNormal_opow one_lt_omega0).lt_iff_exists_lt isSuccLimit_omega0).1 hα
  obtain ⟨n, rfl⟩ := lt_omega0.1 hβ
  refine ⟨max 1 n, le_max_left _ _, hαβ.trans_le ?_⟩
  exact (isNormal_opow one_lt_omega0).monotone (by exact_mod_cast le_max_right 1 n)

theorem idx_append (L₁ L₂ : List ℕ) :
    RnSigmaOmegaOmega.idx (L₁ ++ L₂) = RnSigmaOmegaOmega.idx L₂ + RnSigmaOmegaOmega.idx L₁ := by
  induction L₁ with
  | nil => simp [RnSigmaOmegaOmega.idx]
  | cons m L₁ ih =>
    simp only [List.cons_append, RnSigmaOmegaOmega.idx, ih, add_assoc]

theorem exists_list_idx_lt_pow : ∀ (k : ℕ) (α : Ord), α < ω ^ (k : Ord) →
    ∃ L : List ℕ, RnSigmaOmegaOmega.idx L = α
  | 0, α, hα => by
    rw [Nat.cast_zero, opow_zero, Order.lt_one_iff] at hα
    exact ⟨[], by simp [RnSigmaOmegaOmega.idx, hα]⟩
  | k + 1, α, hα => by
    have hpow : ω ^ ((k + 1 : ℕ) : Ord) = ω ^ (k : Ord) * ω := by
      rw [Nat.cast_succ, opow_add, opow_one]
    rw [hpow] at hα
    have hpos : (0 : Ord) < ω ^ (k : Ord) := opow_pos _ omega0_pos
    have hq_lt : α / ω ^ (k : Ord) < ω := by
      by_contra hge
      have hle : ω ^ (k : Ord) * ω ≤ α :=
        (mul_le_mul' le_rfl (not_lt.1 hge)).trans (Ordinal.mul_div_le α _)
      exact not_le.2 hα hle
    obtain ⟨n, hn⟩ := lt_omega0.1 hq_lt
    have hr_lt : α % ω ^ (k : Ord) < ω ^ (k : Ord) := Ordinal.mod_lt α hpos.ne'
    obtain ⟨Lr, hLr⟩ := exists_list_idx_lt_pow k (α % ω ^ (k : Ord)) hr_lt
    refine ⟨Lr ++ List.replicate n k, ?_⟩
    rw [idx_append, hLr]
    have hrep := RnSigmaOmegaOmega.idx_rep k [] n
    simp only [List.append_nil, RnSigmaOmegaOmega.idx, zero_add] at hrep
    rw [hrep, ← hn]
    exact Ordinal.div_add_mod α (ω ^ (k : Ord))

theorem exists_list_idx {α : Ord} (hα : α < ω ^ ω) :
    ∃ L : List ℕ, RnSigmaOmegaOmega.idx L = α := by
  obtain ⟨m, _, hm⟩ := exists_pow_gt hα
  exact exists_list_idx_lt_pow m α hm

theorem opow_dvd_add_opow (β : Ord) (m : ℕ) : ω ^ (m : Ord) ∣ β + ω ^ (m : Ord) := by
  have hpos : (0 : Ord) < ω ^ (m : Ord) := opow_pos _ omega0_pos
  have hr : β % ω ^ (m : Ord) < ω ^ (m : Ord) := Ordinal.mod_lt β hpos.ne'
  have habs : β % ω ^ (m : Ord) + ω ^ (m : Ord) = ω ^ (m : Ord) :=
    (isPrincipal_add_iff_add_left_eq_self.1 (isPrincipal_add_omega0_opow (m : Ord))) _ hr
  refine ⟨β / ω ^ (m : Ord) + 1, ?_⟩
  conv_lhs => rw [← Ordinal.div_add_mod β (ω ^ (m : Ord))]
  rw [add_assoc, habs, mul_add_one]

theorem omega_mul_lim {q : Ord} (_hq : 0 < q) : ∀ x < ω * q, x + 1 < ω * q := by
  intro x hx
  have hq' : x / ω < q := by
    by_contra hge
    exact not_le.2 hx ((mul_le_mul' le_rfl (not_lt.1 hge)).trans (Ordinal.mul_div_le x ω))
  have hr : x % ω < ω := Ordinal.mod_lt x omega0_pos.ne'
  have hr1 : x % ω + 1 < ω := isSuccLimit_omega0.succ_lt hr
  calc x + 1 = ω * (x / ω) + (x % ω + 1) := by
        rw [← add_assoc, Ordinal.div_add_mod]
    _ < ω * (x / ω) + ω := (add_lt_add_iff_left _).2 hr1
    _ = ω * (x / ω + 1) := (mul_add_one ω _).symm
    _ ≤ ω * q := mul_le_mul' le_rfl (Order.add_one_le_of_lt hq')

theorem not_opow_dvd_succ (β : Ord) {k : ℕ} (hk : 1 ≤ k) : ¬ (ω ^ (k : Ord) ∣ β + 1) := by
  rintro ⟨q, hq⟩
  have hq0 : 0 < q := by
    by_contra hle
    have : q = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hle)
    rw [this, mul_zero] at hq
    exact (zero_lt_one.trans_le le_add_self).ne' hq
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmul : ω ^ ((k' + 1 : ℕ) : Ord) * q = ω ^ (k' : Ord) * (ω * q) := by
    rw [Nat.cast_succ, opow_add, opow_one, mul_assoc]
  rw [hmul] at hq
  have hlt : β < ω ^ (k' : Ord) * (ω * q) := by rw [← hq]; exact lt_add_one β
  have hdiv_lt : β / ω ^ (k' : Ord) < ω * q := by
    by_contra hge
    exact not_le.2 hlt ((mul_le_mul' le_rfl (not_lt.1 hge)).trans (Ordinal.mul_div_le β _))
  have hdiv1 : β / ω ^ (k' : Ord) + 1 < ω * q := omega_mul_lim hq0 _ hdiv_lt
  have hpos : (0 : Ord) < ω ^ (k' : Ord) := opow_pos _ omega0_pos
  have hβ_lt : β < ω ^ (k' : Ord) * (β / ω ^ (k' : Ord) + 1) := by
    rw [mul_add_one]
    conv_lhs => rw [← Ordinal.div_add_mod β (ω ^ (k' : Ord))]
    exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt β hpos.ne')
  have hβ1_le : β + 1 ≤ ω ^ (k' : Ord) * (β / ω ^ (k' : Ord) + 1) :=
    Order.add_one_le_of_lt hβ_lt
  have hstrict : ω ^ (k' : Ord) * (β / ω ^ (k' : Ord) + 1) < ω ^ (k' : Ord) * (ω * q) :=
    (mul_lt_mul_iff_of_pos_left hpos).2 hdiv1
  exact not_le.2 (hβ1_le.trans_lt hstrict) hq.symm.le

theorem exists_cofinal_dvd {α : Ord} {j : ℕ} (hα : 0 < α)
    (hdvd : ω ^ ((j + 1 : ℕ) : Ord) ∣ α) :
    ∀ β < α, ∃ γ, β < γ ∧ γ < α ∧ 0 < γ ∧ ω ^ (j : Ord) ∣ γ := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : 0 < q := by
    by_contra hle
    have : q = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hle)
    rw [this, mul_zero] at hq
    exact hα.ne' hq
  have hmul : α = ω ^ (j : Ord) * (ω * q) := by
    rw [hq, Nat.cast_succ, opow_add, opow_one, mul_assoc]
  have hpos : (0 : Ord) < ω ^ (j : Ord) := opow_pos _ omega0_pos
  intro β hβ
  set γ := ω ^ (j : Ord) * (β / ω ^ (j : Ord) + 1) with hγ_def
  have hdiv_lt : β / ω ^ (j : Ord) < ω * q := by
    by_contra hge
    have : α ≤ β := by
      rw [hmul]
      exact (mul_le_mul' le_rfl (not_lt.1 hge)).trans (Ordinal.mul_div_le β _)
    exact not_le.2 hβ this
  refine ⟨γ, ?_, ?_, ?_, ⟨_, rfl⟩⟩
  · rw [hγ_def, mul_add_one]
    conv_lhs => rw [← Ordinal.div_add_mod β (ω ^ (j : Ord))]
    exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt β hpos.ne')
  · rw [hγ_def, hmul]
    exact (mul_lt_mul_iff_of_pos_left hpos).2 (omega_mul_lim hq0 _ hdiv_lt)
  · rw [hγ_def]
    exact mul_pos hpos (zero_lt_one.trans_le le_add_self)

/-- Any reaching root `X < ε_(ω^m)` (reaching all `X + d` for `d < E`, with `E > 1` additively
principal) satisfies `IsoBelow rows (X + 1) 1 E`, shifting patterns from `(0, E)` into
`(X, X + E)` and back. -/
theorem iso_succ_one (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m)
    {X E : Ord} (hEap : IsPrincipal (· + ·) E) (hE1 : (1 : Ord) < E)
    (hX : X < ε_ (ω ^ (m : Ord))) (hXr : ∀ d < E, rows 1 X (X + d)) :
    IsoBelow rows (X + 1) 1 E := by
  have hlim : ∀ o < E, o + 1 < E := fun _ ho => hEap ho hE1
  have h1E : (1 : Ord) + E = E :=
    (isPrincipal_add_iff_add_left_eq_self.1 hEap) 1 hE1
  have hCA_X : ConstAbove rows (X + 1) E := by
    have key : ∀ u < X + 1, ∀ y, X + 1 ≤ y → y < X + 1 + E →
        (rows 1 u y ↔ (u = X ∨ rows 1 u X)) ∧ ¬ rows 2 u y := by
      intro u hu y hy1 hy2
      have hXy : X < y := (lt_add_one X).trans_le hy1
      have ey := offset_eq hXy.le
      set d := y - X
      have hd0 : 0 < d := by
        have : X + 0 < X + d := by simpa [ey] using hXy
        exact (add_lt_add_iff_left X).1 this
      have hdE : d < E := by
        rw [add_assoc, h1E, ← ey] at hy2
        exact (add_lt_add_iff_left X).1 hy2
      have hdm : d + (m : Ord) < E := RnUpperWitness.add_nat_lt hlim hdE m
      have hXdm : rows 1 X (X + d + (m : Ord)) := by rw [add_assoc]; exact hXr _ hdm
      rcases (Order.lt_add_one_iff.1 hu).lt_or_eq with huX | rfl
      · obtain ⟨h1, h2⟩ := RnUpperWitness.root_atoms hR hm hX hXdm huX
        rw [ey] at h1 h2
        exact ⟨⟨fun h => Or.inr (h1.1 h), fun h => h.elim (fun e => (huX.ne e).elim) h1.2⟩, h2⟩
      · obtain ⟨h1, h2⟩ := RnUpperWitness.zero_atoms_of_reach hR hm hX hXdm le_rfl
        rw [ey] at h1 h2
        exact ⟨⟨fun _ => Or.inl rfl, fun _ => h1⟩, fun h => hd0.ne' (h2.1 h)⟩
    intro u hu y z hy1 hy2 hz1 hz2
    obtain ⟨hy_1, hy_2⟩ := key u hu y hy1 hy2
    obtain ⟨hz_1, hz_2⟩ := key u hu z hz1 hz2
    exact ⟨hy_1.trans hz_1.symm, iff_of_false hy_2 hz_2⟩
  have hCA_1 : ConstAbove rows 1 E := by
    intro u hu y z hy1 _ hz1 _
    have hu0 : u = 0 := Order.lt_one_iff.1 hu
    subst hu0
    have hy0 : (0 : Ord) < y := zero_lt_one.trans_le hy1
    have hz0 : (0 : Ord) < z := zero_lt_one.trans_le hz1
    have hn1y : ¬ rows 1 0 y := fun h => hardWall_zero hR 0 le_rfl y hy0 h
    have hn1z : ¬ rows 1 0 z := fun h => hardWall_zero hR 0 le_rfl z hz0 h
    exact ⟨iff_of_false hn1y hn1z,
      iff_of_false (fun h => hn1y (rows2_rows1 hR h)) (fun h => hn1z (rows2_rows1 hR h))⟩
  intro a b hab hb
  have hCA_Xb : ConstAbove rows (X + 1) b := fun u hu y z hy1 hy2 hz1 hz2 =>
    hCA_X u hu y z hy1 (hy2.trans ((add_lt_add_iff_left _).2 hb))
      hz1 (hz2.trans ((add_lt_add_iff_left _).2 hb))
  have hCA_1b : ConstAbove rows 1 b := fun u hu y z hy1 hy2 hz1 hz2 =>
    hCA_1 u hu y z hy1 (hy2.trans ((add_lt_add_iff_left _).2 hb))
      hz1 (hz2.trans ((add_lt_add_iff_left _).2 hb))
  have hI : IsoBelow rows (X + 1) 1 (b + 1) := by
    apply iso_of_zeroC hR hCA_Xb hCA_1b
    intro c hc _
    rcases eq_zero_or_pos c with rfl | hc0
    · simp only [add_zero]
      exact ⟨iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _),
        iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)⟩
    · have hn1X : ¬ rows 1 (X + 1) (X + 1 + c) := not_rows1_succ hR (lt_add_pos (X + 1) hc0)
      have hn11 : ¬ rows 1 (1 : Ord) (1 + c) := by
        have : (0 : Ord) + 1 < (0 : Ord) + 1 + c := by simpa using lt_add_pos (1 : Ord) hc0
        simpa using not_rows1_succ hR this
      exact ⟨iff_of_false hn1X hn11,
        iff_of_false (fun h => hn1X (rows2_rows1 hR h)) (fun h => hn11 (rows2_rows1 hR h))⟩
  exact hI a b hab (lt_add_one b)

theorem pat_one_lt_source (hR : presents (· ≤ 2) false rows) {L : List ℕ} {c e : Ord}
    (hP : RnSigmaOmegaOmega.Pat rows L c e) : (1 : Ord) < c := by
  have hce : c < e := hP.lt
  have h1 : rows 1 c e := by cases L <;> exact hP.2
  by_contra hle
  rcases Order.le_one_iff.1 (not_lt.1 hle) with rfl | rfl
  · exact hardWall_zero hR 0 le_rfl e hce h1
  · have hce' : (0 : Ord) + 1 < e := by simpa using hce
    have h1' : rows 1 ((0 : Ord) + 1) e := by simpa using h1
    exact not_rows1_succ hR hce' h1'


/-! ### 5. Inductive calibration `EpsData rows α` for all `α < ω^ω` -/

structure EpsData (rows : Rows) (α : Ord) : Prop where
  ow : 0 < α → OpenWall rows (ε_ α)
  roots : RnUpperWitness.Roots rows (ε_ α)
  pair : rows 2 (ε_ α * ω) (ε_ α * (ω + 1))
  reach : ∀ k : ℕ, 0 < α → (ω ^ (k : Ord) ∣ α) →
    rows 1 (ε_ α * ω) (ε_ α * (ω + 1) + (k : Ord))
  pat : ∀ L : List ℕ, RnSigmaOmegaOmega.idx L = α →
    ∃ c e, c < e ∧ e < ε_ (α + 1) ∧ RnSigmaOmegaOmega.Pat rows L c e

/-- Shared construction of `Pat rows L` at `α > 0` from `IH`, `BlockData`, `pair`, and `reach`. -/
theorem pat_of_data (hR : presents (· ≤ 2) false rows) {α : Ord} {m : ℕ}
    (hα0 : 0 < α) (D : BlockData rows (ε_ α) m)
    (hpair : rows 2 (ε_ α * ω) (ε_ α * (ω + 1)))
    (hreach : ∀ k : ℕ, (ω ^ (k : Ord) ∣ α) →
      rows 1 (ε_ α * ω) (ε_ α * (ω + 1) + (k : Ord)))
    (IH : ∀ γ < α, EpsData rows γ) :
    ∀ L : List ℕ, RnSigmaOmegaOmega.idx L = α →
      ∃ c e, c < e ∧ e < ε_ (α + 1) ∧ RnSigmaOmegaOmega.Pat rows L c e := by
  intro L hL
  cases L with
  | nil =>
    simp only [RnSigmaOmegaOmega.idx] at hL
    exact absurd hL.symm hα0.ne'
  | cons r L₀ =>
    simp only [RnSigmaOmegaOmega.idx] at hL
    have hL₀_lt : RnSigmaOmegaOmega.idx L₀ < α := by
      rw [← hL]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    have hdvd : ω ^ (r : Ord) ∣ α := by
      rw [← hL]; exact opow_dvd_add_opow _ r
    obtain ⟨c', e', hc'e', he'_lt, hP'⟩ := (IH _ hL₀_lt).pat L₀ rfl
    have he'_lt_E : e' < ε_ α :=
      he'_lt.trans_le ((veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt hL₀_lt))
    have hc'1 : (1 : Ord) < c' := pat_one_lt_source hR hP'
    have hI := iso_succ_one hR D.hm (eps_ap α) (one_lt_eps α) D.lev (D.top hR)
    have ec' := offset_eq hc'1.le
    have ee' := offset_eq (hc'1.le.trans hc'e'.le)
    have hsub_le : c' - 1 ≤ e' - 1 := sub_mono (hc'1.le.trans hc'e'.le) hc'e'.le
    have hsub_lt : e' - 1 < ε_ α := (Ordinal.sub_le_self e' 1).trans_lt he'_lt_E
    have hP'_rew : RnSigmaOmegaOmega.Pat rows L₀ (1 + (c' - 1)) (1 + (e' - 1)) := by
      rwa [ec', ee']
    have hP_shift := pat_shift hI L₀ (c' - 1) (e' - 1) hsub_le hsub_lt hP'_rew
    refine ⟨ε_ α * ω, ε_ α * (ω + 1) + (r : Ord), ?_, ?_, ?_⟩
    · exact ((mul_lt_mul_iff_of_pos_left (epsilon_pos α)).2 (lt_add_one ω)).trans_le le_self_add
    · exact RnUpperWitness.add_nat_lt (fun _ ho => RnSigmaOmegaOmega.add_one_lt_epsilon ho)
        (eps_mul_omega_add_one_lt_eps_succ α) r
    · refine ⟨⟨ε_ α * (ω + 1), ⟨⟨ε_ α * ω + 1 + (e' - 1),
        ⟨ε_ α * ω + 1 + (c' - 1), (lt_add_one _).trans_le le_self_add, hP_shift⟩, ?_⟩,
        hpair⟩, le_rfl⟩, hreach r hdvd⟩
      rw [add_assoc, ee', mul_add_one]
      exact (add_lt_add_iff_left _).2 he'_lt_E

theorem epsData_zero (hR : presents (· ≤ 2) false rows) : EpsData rows 0 where
  ow h := absurd h (lt_irrefl 0)
  roots := RnUpperWitness.roots_epsilon_zero hR
  pair := by rw [mul_add_one]; exact RnUpperWitness.firstPair_via_roots hR
  reach _ h _ := absurd h (lt_irrefl 0)
  pat L hL := by
    cases L with
    | nil =>
      have hfp : rows 2 (ε_ 0 * ω) (ε_ 0 * (ω + 1)) := by
        rw [mul_add_one]; exact RnUpperWitness.firstPair_via_roots hR
      refine ⟨ε_ 0 * ω, ε_ 0 * (ω + 1),
        (mul_lt_mul_iff_of_pos_left (epsilon_pos 0)).2 (lt_add_one ω),
        eps_mul_omega_add_one_lt_eps_succ 0, ?_⟩
      exact ⟨⟨ε_ 0 * (ω + 1), ⟨(mul_lt_mul_iff_of_pos_left (epsilon_pos 0)).2 (lt_add_one ω),
        hfp⟩, le_rfl⟩, rows2_rows1 hR hfp⟩
    | cons r L₀ =>
      simp only [RnSigmaOmegaOmega.idx] at hL
      have hpos : (0 : Ord) < RnSigmaOmegaOmega.idx L₀ + ω ^ (r : Ord) :=
        (opow_pos _ omega0_pos).trans_le le_add_self
      exact absurd hL hpos.ne'

theorem epsData_succ (hR : presents (· ≤ 2) false rows) {β : Ord}
    (hβ_lt : β + 1 < ω ^ ω) (IH : ∀ γ < β + 1, EpsData rows γ) :
    EpsData rows (β + 1) := by
  obtain ⟨m, hm, hm_gt⟩ := exists_pow_gt hβ_lt
  obtain ⟨Lβ, hLβ⟩ := exists_list_idx ((lt_add_one β).trans hβ_lt)
  obtain ⟨c₀, e₀, hc₀e₀, he₀_lt, hP₀⟩ := (IH β (lt_add_one β)).pat Lβ hLβ
  set E := ε_ (β + 1) with hE_def
  have hEap : IsPrincipal (· + ·) E := eps_ap (β + 1)
  have hE1 : (1 : Ord) < E := one_lt_eps (β + 1)
  have hPE : P < E := P_lt_eps (zero_lt_one.trans_le le_add_self)
  have hElev : E * ω < ε_ (ω ^ (m : Ord)) := eps_mul_omega_lt_eps_pow hm_gt
  have hElt_lev : E < ε_ (ω ^ (m : Ord)) := by
    have h1 : E < E * ω := by
      have h := (mul_lt_mul_iff_of_pos_left (epsilon_pos (β + 1))).2 (natCast_lt_omega0 1)
      simpa only [Nat.cast_one, mul_one] using h
    exact h1.trans hElev
  -- Seed term `t₀ := .gen Lβ (.wrap .nil .nil)` of value `ε_ β + 1`
  let t₀ : RnSigmaOmegaOmega.Tm := .gen Lβ (.wrap .nil .nil)
  have hval_t₀ : RnSigmaOmegaOmega.val t₀ = ε_ β + 1 := by
    simp [t₀, RnSigmaOmegaOmega.val, hLβ]
  have hnfp_t₀ : nfp (fun a => ω ^ a) (RnSigmaOmegaOmega.val t₀) = E := by
    rw [hval_t₀, hE_def]
    have h := epsilon_succ_eq_nfp β
    rw [Order.succ_eq_add_one, Order.succ_eq_add_one] at h
    exact h.symm
  have hC₀ : RnSigmaOmegaOmega.Cov rows t₀ 1 (e₀ + 1) := by
    refine ⟨e₀, ⟨c₀, pat_one_lt_source hR hP₀, hP₀⟩, ?_⟩
    exact ⟨e₀ + 1, ⟨e₀ + 1, lt_add_one e₀, le_rfl, rows_refl hR one_pos (by decide) _⟩, le_rfl⟩
  have he₀1_lt : e₀ + 1 < E := RnSigmaOmegaOmega.add_one_lt_epsilon he₀_lt
  -- Every additively principal `X` with `max P (e₀ + 1) < X ≤ E` is an open wall.
  have how_prin : ∀ X, IsPrincipal (· + ·) X → P < X → e₀ + 1 < X → X ≤ E → OpenWall rows X := by
    intro X hXap hPX heX hXE u hu z hz huz
    have huX : rows 1 u X := RnUpperWitness.rows1_between' hR hu.le hz huz
    have hle := tower_le_of_reach_gen hR hm hXap hPX hu
      ((hu.trans_le hXE).trans hElt_lev) huX hC₀ heX
    rw [hnfp_t₀] at hle
    exact not_le.2 (hu.trans_le hXE) hle
  have hEow : OpenWall rows E := how_prin E hEap hPE he₀1_lt le_rfl
  -- Reach tower `F η := ω ^ (B + η)` for `η < E`
  set B := max P (e₀ + 1) + 1 with hB_def
  have hB_lt : B < E := RnSigmaOmegaOmega.add_one_lt_epsilon (max_lt hPE he₀1_lt)
  let F : Ord → Ord := fun η => ω ^ (B + η)
  have hF_ap : ∀ η, IsPrincipal (· + ·) (F η) := fun η => isPrincipal_add_omega0_opow (B + η)
  have hP_lt_F : ∀ η, P < F η := fun η =>
    ((le_max_left P (e₀ + 1)).trans_lt (lt_add_one _)).trans_le
      (le_self_add.trans (right_le_opow _ one_lt_omega0))
  have he_lt_F : ∀ η, e₀ + 1 < F η := fun η =>
    ((le_max_right P (e₀ + 1)).trans_lt (lt_add_one _)).trans_le
      (le_self_add.trans (right_le_opow _ one_lt_omega0))
  have hF_lt : ∀ {η}, η < E → F η < E := fun {η} hη => by
    have h := (opow_lt_opow_iff_right one_lt_omega0).2 (hEap hB_lt hη)
    rwa [omega0_opow_epsilon] at h
  have hF_mono : ∀ {η₁ η₂}, η₁ < η₂ → F η₁ < F η₂ := fun h =>
    (opow_lt_opow_iff_right one_lt_omega0).2 ((add_lt_add_iff_left B).2 h)
  have h1_lt_F : ∀ η, (1 : Ord) < F η := fun η =>
    (Order.one_le_iff_pos.2 P_pos).trans_lt (hP_lt_F η)
  have hle_F : ∀ η, η ≤ F η := fun η =>
    le_add_self.trans (right_le_opow _ one_lt_omega0)
  have hF_ow : ∀ {η}, η < E → OpenWall rows (F η) := fun hη =>
    how_prin (F _) (hF_ap _) (hP_lt_F _) (he_lt_F _) (hF_lt hη).le
  have hF_not_succ : ∀ η z, z + 1 ≠ F η := fun η =>
    not_succ_of_principal (hF_ap η) (h1_lt_F η)
  have hF_reach : ∀ η, η < E → ∀ c ≤ η, rows 1 (F η) (F η + c) := by
    intro η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      intro hη
      have hstep : ∀ η' < η, rows 1 (F η) (F η + (η' + 1)) := fun η' hη' =>
        (reach_step hR (hF_ow hη) (hF_ap η) (h1_lt_F η) (hF_ow (hη'.trans hη))
          (zero_lt_one.trans (h1_lt_F η')) (hF_not_succ η') (hF_mono hη')
          (hη'.trans_le (hle_F η)) (ih η' hη' (hη'.trans hη))).2
      have hlt : ∀ c < η, rows 1 (F η) (F η + c) := fun c hc =>
        RnUpperWitness.rows1_between' hR le_self_add
          ((add_le_add_iff_left _).2 (le_self_add : c ≤ c + 1)) (hstep c hc)
      intro c hc
      rcases hc.lt_or_eq with hc | rfl
      · exact hlt c hc
      · rcases eq_zero_or_pos c with h0 | hc0
        · rw [h0, add_zero]; exact rows_refl hR one_pos (by decide) _
        · by_cases hsucc : ∃ η', η' + 1 = c
          · obtain ⟨η', rfl⟩ := hsucc
            exact hstep η' (lt_add_one η')
          · refine RnUpperWitness.reach_closed_block hR (fun o ho => ?_) hc0 hlt
            rcases (Order.add_one_le_of_lt ho).lt_or_eq with h1 | h1
            · exact h1
            · exact absurd ⟨o, h1⟩ hsucc
  have hE_reach : ∀ c < E, rows 1 E (E + c) := fun c hc =>
    RnUpperWitness.rows1_between' hR le_self_add
      ((add_le_add_iff_left _).2 (le_self_add : c ≤ c + 1))
      (reach_step hR hEow hEap hE1 (hF_ow hc) (zero_lt_one.trans (h1_lt_F c))
        (hF_not_succ c) (hF_lt hc) hc (hF_reach c hc)).2
  -- Coverings for all iterates `tw t₀ k` below `E`
  have htw_cov : ∀ k : ℕ, ∃ y < E, RnSigmaOmegaOmega.Cov rows (RnSigmaOmegaOmega.tw t₀ k) 1 y := by
    intro k
    induction k with
    | zero => exact ⟨e₀ + 1, he₀1_lt, hC₀⟩
    | succ k ih =>
      obtain ⟨y, hyE, hCy⟩ := ih
      set η := ω ^ (y + 1) with hη_def
      have hη_ap : IsPrincipal (· + ·) η := isPrincipal_add_omega0_opow (y + 1)
      have hη1 : (1 : Ord) < η := by
        rw [hη_def]
        have hpos : (0 : Ord) < y + 1 := zero_lt_one.trans_le (le_add_self : (1 : Ord) ≤ y + 1)
        have h := (opow_lt_opow_iff_right one_lt_omega0).2 hpos
        simpa only [opow_zero] using h
      have hy_lt_η : y < η :=
        (lt_add_one y).trans_le (right_le_opow (y + 1) one_lt_omega0)
      have hηE : η < E := by
        have := (opow_lt_opow_iff_right one_lt_omega0).2 (RnSigmaOmegaOmega.add_one_lt_epsilon hyE)
        rwa [omega0_opow_epsilon] at this
      have hI := iso_succ_one hR hm hη_ap hη1 ((hF_lt hηE).trans hElt_lev)
        (fun d hd => hF_reach η hηE d hd.le)
      have h1y : (1 : Ord) ≤ y := hCy.le
      have ey := offset_eq h1y
      have hCy' : RnSigmaOmegaOmega.Cov rows (RnSigmaOmegaOmega.tw t₀ k) (1 + 0) (1 + (y - 1)) := by
        simpa [ey] using hCy
      have hC_shift := covS_shift hI (RnSigmaOmegaOmega.tw t₀ k) 0 (y - 1) (zero_le : (0 : Ord) ≤ y - 1)
        ((Ordinal.sub_le_self y 1).trans_lt hy_lt_η) hCy'
      rw [add_zero, add_assoc, ey] at hC_shift
      have hC_mono := covS_mono (RnSigmaOmegaOmega.tw t₀ k) hC_shift le_self_add le_rfl
      refine ⟨F η + y, hEap (hF_lt hηE) hyE, ?_⟩
      exact ⟨F η + y, ⟨F η, h1_lt_F η, hC_mono, hF_reach η hηE y hy_lt_η.le⟩, le_rfl⟩
  -- Assemble `BlockData rows E m`
  have D : BlockData rows E m := by
    refine ⟨hm, hEow, hEap, hPE, hElev, hE_reach, ?_⟩
    intro l _ hlE _
    have hBl_lt : B + l < E := hEap hB_lt hlE
    rw [← hnfp_t₀] at hBl_lt
    obtain ⟨k, hk⟩ := (lt_nfp_iff (f := fun a => ω ^ a)).1 hBl_lt
    obtain ⟨y, hyE, hCy⟩ := htw_cov k
    refine ⟨F l, RnSigmaOmegaOmega.tw t₀ k, zero_lt_one.trans (h1_lt_F l), hF_lt hlE,
      fun c hc => hF_reach l hlE c hc.le, ?_, ⟨y, hyE, hCy⟩⟩
    rw [RnSigmaOmegaOmega.val_tw]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 hk
  have hpair := D.pair hR
  have hreach_succ : ∀ k : ℕ, (ω ^ (k : Ord) ∣ β + 1) →
      rows 1 (E * ω) (E * (ω + 1) + (k : Ord)) := by
    intro k hk
    cases k with
    | zero => simpa using rows2_rows1 hR hpair
    | succ k' => exact absurd hk (not_opow_dvd_succ β (Nat.succ_pos k'))
  exact ⟨fun _ => hEow, D.roots hR, hpair, fun k _ hk => hreach_succ k hk,
    pat_of_data hR (zero_lt_one.trans_le le_add_self) D hpair hreach_succ IH⟩

theorem epsData_limit (hR : presents (· ≤ 2) false rows) {α : Ord}
    (hlim : Order.IsSuccLimit α) (hα_lt : α < ω ^ ω) (IH : ∀ γ < α, EpsData rows γ) :
    EpsData rows α := by
  obtain ⟨m, hm, hm_gt⟩ := exists_pow_gt hα_lt
  set E := ε_ α with hE_def
  have hα0 : 0 < α := hlim.bot_lt
  have hEap : IsPrincipal (· + ·) E := eps_ap α
  have hE1 : (1 : Ord) < E := one_lt_eps α
  have hPE : P < E := P_lt_eps hα0
  have hElev : E * ω < ε_ (ω ^ (m : Ord)) := eps_mul_omega_lt_eps_pow hm_gt
  have hEow : OpenWall rows E := by
    intro u hu z hz huz
    obtain ⟨γ, hγα, huγ⟩ := ((isNormal_veblen 1).lt_iff_exists_lt hlim).1 hu
    have hγ1 : γ + 1 < α := hlim.succ_lt hγα
    have hu' : u < ε_ (γ + 1) := huγ.trans ((veblen_right_strictMono 1) (lt_add_one γ))
    have hz' : ε_ (γ + 1) ≤ z := ((veblen_right_strictMono 1) hγ1).le.trans hz
    exact (IH (γ + 1) hγ1).ow (zero_lt_one.trans_le le_add_self) u hu' z hz' huz
  have hE_reach : ∀ c < E, rows 1 E (E + c) := by
    intro c hc
    obtain ⟨γ, hγα, hcγ⟩ := ((isNormal_veblen 1).lt_iff_exists_lt hlim).1 hc
    have hγ1 : γ + 1 < α := hlim.succ_lt hγα
    have hγ1_pos : 0 < γ + 1 := zero_lt_one.trans_le le_add_self
    set X := ε_ (γ + 1)
    have hcX : c < X := hcγ.trans ((veblen_right_strictMono 1) (lt_add_one γ))
    have hXE : X < E := (veblen_right_strictMono 1) hγ1
    have hX_reach : ∀ d ≤ c, rows 1 X (X + d) := by
      intro d hd
      have h := (IH (γ + 1) hγ1).roots.blk 1 le_rfl d (hd.trans_lt hcX)
      simpa [Nat.cast_one, mul_one] using h
    have hstep := reach_step hR hEow hEap hE1 ((IH (γ + 1) hγ1).ow hγ1_pos)
      (epsilon_pos _) (not_succ_of_principal (eps_ap (γ + 1)) (one_lt_eps (γ + 1)))
      hXE hc hX_reach
    exact RnUpperWitness.rows1_between' hR le_self_add
      ((add_le_add_iff_left E).2 le_self_add) hstep.2
  -- Assemble `BlockData rows E m`
  have D : BlockData rows E m := by
    refine ⟨hm, hEow, hEap, hPE, hElev, hE_reach, ?_⟩
    intro l _ hlE _
    obtain ⟨γ, hγα, hlγ⟩ := ((isNormal_veblen 1).lt_iff_exists_lt hlim).1 hlE
    have hγ1 : γ + 1 < α := hlim.succ_lt hγα
    have hγ2 : γ + 1 + 1 < α := hlim.succ_lt hγ1
    have hγ3 : γ + 1 + 1 + 1 < α := hlim.succ_lt hγ2
    obtain ⟨L, hL⟩ := exists_list_idx (hγ2.trans hα_lt)
    obtain ⟨c₀, e₀, _, he₀_lt, hP₀⟩ := (IH (γ + 1 + 1) hγ2).pat L hL
    have he₀_lt_E : e₀ < E := he₀_lt.trans ((veblen_right_strictMono 1) hγ3)
    have hlδ : l < ε_ (γ + 1) := hlγ.trans ((veblen_right_strictMono 1) (lt_add_one γ))
    refine ⟨ε_ (γ + 1), .gen L .nil, epsilon_pos _, (veblen_right_strictMono 1) hγ1,
      fun c hc => by
        simpa [Nat.cast_one, mul_one] using (IH (γ + 1) hγ1).roots.blk 1 le_rfl c (hc.trans hlδ),
      ?_, ⟨e₀, he₀_lt_E, ⟨e₀, ⟨c₀, pat_one_lt_source hR hP₀, hP₀⟩, le_rfl⟩⟩⟩
    simp only [RnSigmaOmegaOmega.val, hL, add_zero, omega0_opow_epsilon]
    exact (veblen_right_strictMono 1) (lt_add_one (γ + 1))
  have hpair := D.pair hR
  -- Prove `reach k` by induction on `k` using `limit_reach_plus`
  have hreach_lim : ∀ k : ℕ, (ω ^ (k : Ord) ∣ α) →
      rows 1 (E * ω) (E * (ω + 1) + (k : Ord)) := by
    intro k
    induction k with
    | zero => intro _; simpa using rows2_rows1 hR hpair
    | succ j ih =>
      intro hdvd
      have hdvd_j : ω ^ (j : Ord) ∣ α := by
        refine dvd_trans ?_ hdvd
        exact ⟨ω, by rw [Nat.cast_succ, opow_add, opow_one]⟩
      have hj_self := ih hdvd_j
      refine limit_reach_plus hR D (eps_mul_principal α) hj_self ?_
      intro c hc
      obtain ⟨β, hβα, hcβ⟩ := ((isNormal_veblen 1).lt_iff_exists_lt hlim).1 hc
      obtain ⟨γ, hβγ, hγα, hγ0, hγdvd⟩ := exists_cofinal_dvd hα0 hdvd β hβα
      have hIHγ := IH γ hγα
      refine ⟨ε_ γ, hcβ.trans ((veblen_right_strictMono 1) hβγ),
        (veblen_right_strictMono 1) hγα, hIHγ.ow hγ0, eps_ap γ, P_lt_eps hγ0,
        fun d hd => by simpa [Nat.cast_one, mul_one] using hIHγ.roots.blk 1 le_rfl d hd,
        fun d hd => RnUpperWitness.rows1_between' hR le_self_add
          (by rw [mul_add_one]; exact (add_le_add_iff_left _).2 hd.le)
          (rows2_rows1 hR hIHγ.pair),
        hIHγ.pair, hIHγ.reach j hγ0 hγdvd⟩
  exact ⟨fun _ => hEow, D.roots hR, hpair, fun k _ hk => hreach_lim k hk,
    pat_of_data hR hα0 D hpair hreach_lim IH⟩

theorem epsData_all (hR : presents (· ≤ 2) false rows) :
    ∀ α : Ord, α < ω ^ ω → EpsData rows α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro hα
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · exact epsData_zero hR
    · rw [Order.succ_eq_add_one] at hα ⊢
      exact epsData_succ hR hα (fun γ hγ => IH γ hγ (hγ.trans hα))
    · exact epsData_limit hR hlim hα (fun γ hγ => IH γ hγ (hγ.trans hα))


/-! ### 6. Unconditional main theorems: `(U_n)`, `σ`, `ν`, `B(n)`, `encoder src1`, and `ι(ν)` -/

/-- All upper witnesses `(U_n)` (`n ≥ 1`) of A-R1082 hold unconditionally in pure `R₂`. -/
theorem upper_witness_all (hR : presents (· ≤ 2) false rows) :
    ∀ n : ℕ, 1 ≤ n →
      rows 1 (ε_ (ω ^ (n : Ord))) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)) ∧
      rows 2 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1)) ∧
      rows 1 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)) := by
  intro n hn
  have hlt : (ω : Ord) ^ (n : Ord) < ω ^ ω :=
    (opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_omega0 n)
  have hD := epsData_all hR (ω ^ (n : Ord)) hlt
  exact RnUpperWitness.upper_of_roots hR hn hD.roots
    (hD.reach n (opow_pos _ omega0_pos) dvd_rfl)

/-- **Unconditional calibration of `σ` in pure `R₂`**: `σ = ε_(ω^ω)`. -/
theorem sigma_eq_eps_omega_omega (hR : presents (· ≤ 2) false rows) :
    RnLimitIterationCode.iterationSup = ε_ (ω ^ ω) :=
  RnSigmaOmegaOmega.sigma_eq_of_upper hR (upper_witness_all hR)

/-- **Unconditional calibration of `ν = lh(σ) = V(S_ω)` in pure `R₂`**:
`ν = ε_(ω^ω) · (ω + 1) + ω + 1`. -/
theorem nu_eq_eps_omega_omega :
    RnSigmaOmegaBound.sOmegaValue = ε_ (ω ^ ω) * (ω + 1) + ω + 1 :=
  RnNu.sOmega_numerical_of_sigma (sigma_eq_eps_omega_omega RnWilken313.presents_rows)

/-- **Unconditional exact value of every sibling landmark `B(n)` (`n ≥ 1`) in pure `R₂`**:
`B(n) = ε_(ω^n) · (ω + 1) + n`. -/
theorem exact_B_value (hR : presents (· ≤ 2) false rows) (n : ℕ) (hn : 1 ≤ n) :
    RnLimitRowCode.value n = ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord) := by
  set E := ε_ (ω ^ (n : Ord)) with hE_def
  have hEpos : 0 < E := epsilon_pos _
  have hEap : IsPrincipal (· + ·) E := eps_ap _
  have hE1 : (1 : Ord) < E := one_lt_eps _
  have hElim : ∀ o < E, o + 1 < E := fun _ ho => hEap ho hE1
  have hlt_pow : (ω : Ord) ^ (n : Ord) < ω ^ ((n + 1 : ℕ) : Ord) :=
    (opow_lt_opow_iff_right one_lt_omega0).2 (by exact_mod_cast Nat.lt_succ_self n)
  have hElev : E * ω < ε_ (ω ^ ((n + 1 : ℕ) : Ord)) := eps_mul_omega_lt_eps_pow hlt_pow
  have hU := upper_witness_all hR n hn
  have hD := epsData_all hR (ω ^ (n : Ord))
    ((opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_omega0 n))
  have hEow : OpenWall rows E := hD.ow (opow_pos _ omega0_pos)
  -- Upper bound
  have hlt1 : E < E * ω := by
    simpa using (mul_lt_mul_iff_of_pos_left hEpos).2 (natCast_lt_omega0 1)
  have hlt2 : E * ω < E * (ω + 1) :=
    (mul_lt_mul_iff_of_pos_left hEpos).2 (lt_add_one ω)
  have hhi : RnLimitRowCode.value n ≤ E * (ω + 1) + (n : Ord) :=
    RnWilkenLandmarksSibling.value_le_of_pair hR hlt1 hlt2 n hU.1 hU.2.2 hU.2.1
  -- Lower bound
  refine le_antisymm hhi ?_
  obtain ⟨_, c, b, _, hcb, _, hc_reach, h2cb, hval⟩ := RnWilkenLandmarksSibling.value_pair hR n
  rw [hval]
  refine add_le_add ?_ le_rfl
  by_contra hlt_b
  have hb_lt : b < E * (ω + 1) := not_le.1 hlt_b
  have hEc : E ≤ c := RnSigmaOmegaOmega.epsilon_omega_pow_le_source hR hn hcb h2cb hc_reach
  -- Helper: a pair `(c, b)` strictly inside `(X, X + E)` with `X` reaching `X + d` (`d < E`)
  -- and `b + n < X + E` shifts down below `E`, contradicting `epsilon_omega_pow_le_source`.
  have no_interior_pair : ∀ X : Ord, X < ε_ (ω ^ ((n + 1 : ℕ) : Ord)) →
      (∀ d < E, rows 1 X (X + d)) → X < c → b < X + E → False := by
    intro X hX hXr hXc hbX
    have hI := iso_succ_one hR (Nat.succ_pos n) hEap hE1 hX hXr
    have hX1c : X + 1 ≤ c := Order.add_one_le_of_lt hXc
    have hX1b : X + 1 ≤ b := hX1c.trans hcb.le
    have h1E : (1 : Ord) + E = E := (isPrincipal_add_iff_add_left_eq_self.1 hEap) 1 hE1
    have hb_lt_E : b - (X + 1) < E := by
      have eb := offset_eq hX1b
      rw [← h1E, ← add_assoc, ← eb] at hbX
      exact (add_lt_add_iff_left (X + 1)).1 hbX
    have hbn_lt_E : b - (X + 1) + (n : Ord) < E := RnUpperWitness.add_nat_lt hElim hb_lt_E n
    have hc_lt_b : c - (X + 1) < b - (X + 1) := by
      have ec := offset_eq hX1c
      have eb := offset_eq hX1b
      rw [← ec, ← eb] at hcb
      exact (add_lt_add_iff_left (X + 1)).1 hcb
    have h2' : rows 2 (1 + (c - (X + 1))) (1 + (b - (X + 1))) := by
      have h2_rew : rows 2 (X + 1 + (c - (X + 1))) (X + 1 + (b - (X + 1))) := by
        rwa [offset_eq hX1c, offset_eq hX1b]
      exact (hI.row (Or.inr rfl) hc_lt_b.le hb_lt_E).1 h2_rew
    have h1' : rows 1 (1 + (c - (X + 1))) (1 + (b - (X + 1)) + (n : Ord)) := by
      rw [add_assoc]
      have h1_rew : rows 1 (X + 1 + (c - (X + 1))) (X + 1 + (b - (X + 1) + (n : Ord))) := by
        rw [← add_assoc, offset_eq hX1c, offset_eq hX1b]; exact hc_reach
      exact (hI.row (Or.inl rfl) (hc_lt_b.le.trans le_self_add) hbn_lt_E).1 h1_rew
    have hE_le := RnSigmaOmegaOmega.epsilon_omega_pow_le_source hR hn
      ((add_lt_add_iff_left (1 : Ord)).2 hc_lt_b) h2' h1'
    have hc'_lt : 1 + (c - (X + 1)) < E := hEap hE1 (hc_lt_b.trans hb_lt_E)
    exact not_le.2 hc'_lt hE_le
  -- Helper: `E * k` reaches `E * ω` for every `k ≥ 1`.
  have hmul_reach_omega : ∀ k : ℕ, 1 ≤ k → rows 1 (E * (k : Ord)) (E * ω) := by
    intro k hk
    have hstep : ∀ j : ℕ, 1 ≤ j → rows 1 (E * (j : Ord)) (E * ((j + 1 : ℕ) : Ord)) := by
      intro j hj
      rw [Nat.cast_succ, mul_add_one]
      exact RnUpperWitness.reach_closed_block hR hElim hEpos (hD.roots.blk j hj)
    have hchain : ∀ d : ℕ, rows 1 (E * (k : Ord)) (E * ((k + d : ℕ) : Ord)) := by
      intro d
      induction d with
      | zero => simpa using rows_refl hR one_pos (by decide) _
      | succ d ih =>
        exact RnUpperWitness.rows1_trans' hR ih
          (by simpa [Nat.add_assoc] using hstep (k + d) (by omega))
    apply RnKappaIndex.rows1_closed hR (mul_le_mul' le_rfl (natCast_lt_omega0 k).le)
    intro z hz
    have hmul_lt : ∃ d : ℕ, z < E * ((k + d : ℕ) : Ord) := by
      obtain ⟨β, hβ, hzβ⟩ :=
        ((isNormal_mul_right hEpos).lt_iff_exists_lt isSuccLimit_omega0).1 hz
      obtain ⟨j, rfl⟩ := lt_omega0.1 hβ
      refine ⟨j, hzβ.trans_le ?_⟩
      exact mul_le_mul' le_rfl (by exact_mod_cast Nat.le_add_left j k)
    obtain ⟨d, hd⟩ := hmul_lt
    exact ⟨E * ((k + d : ℕ) : Ord), hd,
      (mul_lt_mul_iff_of_pos_left hEpos).2 (natCast_lt_omega0 (k + d)), hchain d⟩
  -- Split on `c < E * ω` vs `E * ω ≤ c`
  by_cases hc_om : c < E * ω
  · -- Find `k ≥ 1` with `E * k ≤ c < E * (k + 1)`
    obtain ⟨β, hβ, hcβ⟩ :=
      ((isNormal_mul_right hEpos).lt_iff_exists_lt isSuccLimit_omega0).1 hc_om
    obtain ⟨K, rfl⟩ := lt_omega0.1 hβ
    have hdiv_lt : c / E < ω := by
      by_contra hge
      exact not_le.2 hc_om ((mul_le_mul' le_rfl (not_lt.1 hge)).trans (Ordinal.mul_div_le c E))
    obtain ⟨k, hk_eq⟩ := lt_omega0.1 hdiv_lt
    have hk1 : 1 ≤ k := by
      by_contra hlt1
      have hk0 : k = 0 := by omega
      have hdiv0 : c / E = 0 := by rw [hk_eq, hk0, Nat.cast_zero]
      have hc_lt_E : c < E := by
        conv_lhs => rw [← Ordinal.div_add_mod c E, hdiv0, mul_zero, zero_add]
        exact Ordinal.mod_lt c hEpos.ne'
      exact not_le.2 hc_lt_E hEc
    have hEk_le_c : E * (k : Ord) ≤ c := by
      rw [← hk_eq]; exact Ordinal.mul_div_le c E
    have hc_lt_Ek1 : c < E * (k : Ord) + E := by
      conv_lhs => rw [← Ordinal.div_add_mod c E, hk_eq]
      exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt c hEpos.ne')
    have hEk_lev : E * (k : Ord) < ε_ (ω ^ ((n + 1 : ℕ) : Ord)) :=
      ((mul_lt_mul_iff_of_pos_left hEpos).2 (natCast_lt_omega0 k)).trans hElev
    rcases hEk_le_c.lt_or_eq with hEk_lt_c | hEk_eq_c
    · -- `E * k < c < E * (k + 1)`: first show `b < E * k + E`
      have hb_lt_Ek1 : b < E * (k : Ord) + E := by
        by_contra hge
        have h1_c_Ek1 : rows 1 c (E * (k : Ord) + E) :=
          RnUpperWitness.rows1_between' hR hc_lt_Ek1.le (not_lt.1 hge) (rows2_rows1 hR h2cb)
        -- Shift `c` down via `IsoBelow rows (E * k + 1) 1 E` to contradict `OpenWall rows E`
        have hI := iso_succ_one hR (Nat.succ_pos n) hEap hE1 hEk_lev (hD.roots.blk k hk1)
        have hX1c : E * (k : Ord) + 1 ≤ c := Order.add_one_le_of_lt hEk_lt_c
        set c' := 1 + (c - (E * (k : Ord) + 1))
        have hc'_lt_E : c' < E := by
          have hsub : c - (E * (k : Ord) + 1) < E := by
            have h1E : (1 : Ord) + E = E := (isPrincipal_add_iff_add_left_eq_self.1 hEap) 1 hE1
            have hlt' : E * (k : Ord) + 1 + (c - (E * (k : Ord) + 1)) < E * (k : Ord) + 1 + E := by
              rw [offset_eq hX1c, add_assoc, h1E]
              exact hc_lt_Ek1
            exact (add_lt_add_iff_left _).1 hlt'
          exact hEap hE1 hsub
        have hreach_c' : rows 1 c' E := by
          apply RnKappaIndex.rows1_closed hR hc'_lt_E.le
          intro z hz
          set d := max c' (z + 1)
          have hd_lt_E : d < E := max_lt hc'_lt_E (hElim z hz)
          have h1d : (1 : Ord) ≤ d := (le_self_add : (1 : Ord) ≤ c').trans (le_max_left _ _)
          have hc'_le_d : c - (E * (k : Ord) + 1) ≤ d - 1 := by
            have hle : c' ≤ d := le_max_left _ _
            rw [← offset_eq h1d] at hle
            exact (add_le_add_iff_left (1 : Ord)).1 hle
          have hd1_lt_E : d - 1 < E := (Ordinal.sub_le_self d 1).trans_lt hd_lt_E
          have h1_up : rows 1 (E * (k : Ord) + 1 + (c - (E * (k : Ord) + 1)))
              (E * (k : Ord) + 1 + (d - 1)) := by
            rw [offset_eq hX1c]
            refine RnUpperWitness.rows1_between' hR ?_ ?_ h1_c_Ek1
            · conv_lhs => rw [← offset_eq hX1c]
              exact (add_le_add_iff_left _).2 hc'_le_d
            · rw [add_assoc, offset_eq h1d]
              exact (add_le_add_iff_left _).2 hd_lt_E.le
          have h1_dn : rows 1 c' d := by
            have := (hI.row (Or.inl rfl) hc'_le_d hd1_lt_E).1 h1_up
            rwa [offset_eq h1d] at this
          exact ⟨d, (lt_add_one z).trans_le (le_max_right _ _), hd_lt_E, h1_dn⟩
        exact hEow c' hc'_lt_E E le_rfl hreach_c'
      exact no_interior_pair (E * (k : Ord)) hEk_lev (hD.roots.blk k hk1) hEk_lt_c hb_lt_Ek1
    · -- `c = E * k`: `c` reaches `b + (n + 1)`, contradicting `not_rows2_of_reach_m`
      have hreach_b : rows 1 (E * (k : Ord)) (b + ((n + 1 : ℕ) : Ord)) := by
        by_cases hb_om : b < E * ω
        · have hb_n1 : b + ((n + 1 : ℕ) : Ord) < E * ω := by
            have hlim_om : ∀ o < E * ω, o + 1 < E * ω := fun o ho => by
              obtain ⟨β, hβ, hoβ⟩ :=
                ((isNormal_mul_right hEpos).lt_iff_exists_lt isSuccLimit_omega0).1 ho
              obtain ⟨j, rfl⟩ := lt_omega0.1 hβ
              have ho' : o < E * (j : Ord) + E :=
                hoβ.trans (lt_add_pos _ hEpos)
              have ho1 : o + 1 < E * ((j + 1 : ℕ) : Ord) := by
                rw [Nat.cast_succ, mul_add_one]
                by_cases hle : E * (j : Ord) ≤ o
                · have e := offset_eq hle
                  rw [← e, add_assoc]
                  exact (add_lt_add_iff_left _).2 (hElim _ (by rw [← e] at ho'; exact (add_lt_add_iff_left _).1 ho'))
                · exact (Order.add_one_le_of_lt (not_le.1 hle)).trans_lt (lt_add_pos _ hEpos)
              exact ho1.trans ((mul_lt_mul_iff_of_pos_left hEpos).2 (natCast_lt_omega0 (j + 1)))
            exact RnUpperWitness.add_nat_lt hlim_om hb_om (n + 1)
          exact RnUpperWitness.rows1_between' hR (hEk_le_c.trans (hcb.le.trans le_self_add))
            hb_n1.le (hmul_reach_omega k hk1)
        · have h_om_b : E * ω ≤ b := not_lt.1 hb_om
          have eb := offset_eq h_om_b
          have hd_lt : b - E * ω < E := by
            rw [mul_add_one, ← eb] at hb_lt
            exact (add_lt_add_iff_left _).1 hb_lt
          have htop_reach : rows 1 (E * ω) (b + ((n + 1 : ℕ) : Ord)) := by
            rw [← eb, add_assoc]
            exact hD.roots.top _ (RnUpperWitness.add_nat_lt hElim hd_lt (n + 1))
          exact RnUpperWitness.rows1_trans' hR (hmul_reach_omega k hk1) htop_reach
      rw [← hEk_eq_c] at hcb h2cb
      exact RnUpperWitness.not_rows2_of_reach_m hR (Nat.succ_pos n) hEk_lev hcb hreach_b h2cb
  · -- `E * ω ≤ c < b < E * (ω + 1) = E * ω + E`
    have h_om_c : E * ω ≤ c := not_lt.1 hc_om
    rw [mul_add_one] at hb_lt
    rcases h_om_c.lt_or_eq with h_om_lt_c | h_om_eq_c
    · exact no_interior_pair (E * ω) hElev hD.roots.top h_om_lt_c hb_lt
    · have eb := offset_eq (h_om_c.trans hcb.le)
      have hd_lt : b - E * ω < E := by
        rw [← eb] at hb_lt; exact (add_lt_add_iff_left _).1 hb_lt
      have hreach_b : rows 1 (E * ω) (b + ((n + 1 : ℕ) : Ord)) := by
        rw [← eb, add_assoc]
        exact hD.roots.top _ (RnUpperWitness.add_nat_lt hElim hd_lt (n + 1))
      rw [← h_om_eq_c] at hcb h2cb
      exact RnUpperWitness.not_rows2_of_reach_m hR (Nat.succ_pos n) hElev hcb hreach_b h2cb

section IndexCorollaries

open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnEncoderUnitForest
open LogicUnity.CrossRepo.RnEncoderFamilies
open LogicUnity.CrossRepo.RnKappaIndex

/-- **Unconditional exact value index, root, and κ-fixed-point of `B(n)` (`n ≥ 1`) in pure `R₂`**. -/
theorem exact_B_index (hR : presents (· ≤ 2) false rows) (n : ℕ) (hn : 1 ≤ n) :
    valueIndex (B n) = ε_ (ω ^ (n : Ord)) ∧
      root (rows 1) (B n).1 = ε_ (ω ^ (n : Ord)) ∧
      IsKappaIndex (rows 1) (ε_ (ω ^ (n : Ord))) (ε_ (ω ^ (n : Ord))) :=
  RnIndexOmegaOmega.exact_B_of_upper hR n hn (upper_witness_all hR n hn)

/-- **Unconditional encoder evaluation at `src1` (rank `ε_ω`) in pure `R₂`**:
`encoder 2 src1 _ = B 1`. -/
theorem encoder_src1_eq_B1 (hR : presents (· ≤ 2) false rows) :
    ∃ h : LogicUnity.TrackA.U.t src1 < Proofs.N61.canonicalAnswer 2,
      encoder 2 src1 h = B 1 := by
  have hU1 := upper_witness_all hR 1 le_rfl
  simp only [Nat.cast_one, opow_one] at hU1
  exact RnIndexOmegaOmega.encoder_src1_eq_B1_of_upper1 hR hU1

/-- **Unconditional exact value index of `ν = lh(σ)` and κ-fixed-point at `ε_(ω^ω)` in pure `R₂`**:
`ι(ν) = ε_(ω^ω)` and `κ_(ε_(ω^ω)) = ε_(ω^ω)`. -/
theorem exact_nu_index (hR : presents (· ≤ 2) false rows)
    (ν : Proofs.N61.canonicalRange 2)
    (hν : IsLeast {w : Proofs.N61.canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val} ν) :
    valueIndex ν = ε_ (ω ^ ω) ∧
      IsKappaIndex (rows 1) (ε_ (ω ^ ω)) (ε_ (ω ^ ω)) :=
  RnIndexOmegaOmega.exact_nu_of_upper hR (upper_witness_all hR) ν hν

end IndexCorollaries

end LogicUnity.CrossRepo.RnSigmaExactUnconditional

/-! ### 7. Axiom audit -/

#print axioms LogicUnity.CrossRepo.RnSigmaExactUnconditional.limit_reach_plus
#print axioms LogicUnity.CrossRepo.RnSigmaExactUnconditional.epsData_all
#print axioms LogicUnity.CrossRepo.RnSigmaExactUnconditional.upper_witness_all
#print axioms LogicUnity.CrossRepo.RnSigmaExactUnconditional.sigma_eq_eps_omega_omega
#print axioms LogicUnity.CrossRepo.RnSigmaExactUnconditional.nu_eq_eps_omega_omega
#print axioms LogicUnity.CrossRepo.RnSigmaExactUnconditional.exact_B_value
#print axioms LogicUnity.CrossRepo.RnSigmaExactUnconditional.exact_B_index
#print axioms LogicUnity.CrossRepo.RnSigmaExactUnconditional.encoder_src1_eq_B1
#print axioms LogicUnity.CrossRepo.RnSigmaExactUnconditional.exact_nu_index
