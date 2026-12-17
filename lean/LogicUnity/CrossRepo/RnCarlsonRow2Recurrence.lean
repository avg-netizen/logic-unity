import LogicUnity.CrossRepo.RnCarlsonRecurrence
import LogicUnity.CrossRepo.RnRowKComponents
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy
import R1Calculator.Correctness

/-!
# Carlson (2016) Structural Properties of `R₂`, Part I (§8, Lemmas 8.3–8.7 & Theorems 8.8–8.9):
# The `≤₂`-Minimal Enumeration `ν_{α,ξ}`, `θ₂(α) = μ_α + 1`, `J_{α,ξ}`,
# and the First Recurrence Theorem for `≤₂`

Continues `LogicUnity.CrossRepo.RnCarlsonRecurrence` (which formalized Carlson 2016 Part I
§§4, 5, 7 and §8 Theorem 8.1–Corollary 8.2) unconditionally from `presents (· ≤ 2) false rows`
for `ρ = 1` (pure `R₂`), with zero `sorry`, zero `native_decide`, and standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Divisibility Laws (`dvd_of_rowTwo_dvd`, `dvd_of_rowOne_dvd`, `dvd_sSup`)**:
   For infinite additively indecomposable `α < canonicalAnswer 2` (`κ := kappaVal rows α`),
   `κ ∣ δ` is preserved upwards along `rows 2` and downwards along `rows 1`, and is closed
   under nonempty bounded suprema.
2. **Lemma 8.3 (`isLh_rowOne_eq_lhVal_of_dvd_min2`)**:
   Every `ν ∈ CompI rows α` with `κ ∣ ν` and `MinK rows 2 ν` satisfies `IsLh (rows 1) ν (lhVal α)`.
3. **Lemma 8.4 (`nuSet_sSup_mem`, `nuSet_max_mem`)**:
   `NuSet rows α := {ν ∈ CompI rows α | κ ∣ ν ∧ MinK rows 2 ν}` is nonempty (`κ ∈ NuSet`),
   bounded above by `lhVal α`, and closed under nonempty `sSup`, hence has a maximum element.
4. **Definition 8.5 & Lemma 8.6 (`nuVal`, `lh2`, `muVal`, `theta2`, `blockJ`, `blockJBar`)**:
   `theta2 rows α = muVal rows α + 1`, `nuVal rows α` enumerates `NuSet rows α` continuously
   on `[0, muVal rows α]`, `nuVal 0 = κ`, `lh2 κ = κ`, `nuVal (ξ + 1) = lh2 (nuVal ξ) + κ`,
   `lh2 (nuVal (ξ + 1)) = nuVal (ξ + 1)`, `rows 2 (nuVal ξ) δ ↔ δ ∈ blockJ ξ ∧ κ ∣ δ`,
   `blockJBar` partitions `CompI rows α`, and `[0, lh2 (nuVal ξ)] ≰₂ (lh2 (nuVal ξ), ∞)`.
5. **Lemma 8.7 (`row2_shift_iso`, `nuVal_add_succ`, `lh2_nuVal_add_succ`)**:
   For `ξ < muVal rows α`, `γ ↦ lh2 (nuVal ξ) + γ` is a `{≤, rows 1, rows 2}`-isomorphism
   `[1, ∞) ≅ [lh2 (nuVal ξ) + 1, ∞)` mapping `CompI rows α` onto `[nuVal (ξ + 1), lhVal α]`,
   yielding `(ξ + 1) + muVal = muVal`, `nuVal (ξ + 1 + η) = lh2 (nuVal ξ) + nuVal η`, and
   `lh2 (nuVal (ξ + 1 + η)) = lh2 (nuVal ξ) + lh2 (nuVal η)`.
6. **Theorem 8.8 (`muVal_addIndecomp`, `omega0_le_muVal`, `muVal_exists_opow`)**:
   For every epsilon number `α < canonicalAnswer 2`, `muVal rows α` is an infinite additively
   indecomposable ordinal (`∃ γ > 0, muVal rows α = ω ^ γ`) and `theta2 rows α = muVal rows α + 1`.
7. **Theorem 8.9 (First Recurrence Theorem for `≤₂`, `firstRecurrence_row2_zero_one`,
   `firstRecurrence_row2`, `firstRecurrence_row2_blockJ`)**:
   `blockJBar 0 ≅ blockJBar 1`, and for `ξ < muVal rows α` and `0 < η ≤ muVal rows α`,
   `blockJBar (ξ + η) ≅ blockJBar η` (and `blockJ (ξ + η) ≅ blockJ η`) as `{≤, rows 1, rows 2}`-structures.
8. **Exact Calibration at `α = ε₀` (`muVal_eps0`, `theta2_eps0`, `nuVal_eps0_nat`,
   `nuVal_eps0_omega`, `lh2_nuVal_eps0_omega`)** and `R1Calculator` `< ε₀` checks (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnCarlsonRow2Recurrence

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 (canonicalAnswer)
open Order (IsSuccLimit)
open LogicUnity.CrossRepo.R3FirstLaws (row_succ_respects)
open LogicUnity.CrossRepo.RnSerialCalibration
  (Mx ev SameType sameType_of_rows eval_congr eval_congr_eq
   rows_le rows2_rows1 rows_refl
   push_lt push_ge sub_lt_of_lt_add' diag diag_scope ev_diag tbl)
open LogicUnity.CrossRepo.RnFirstPairWitness (push)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCarlsonRecurrence
open LogicUnity.CrossRepo.RnRowKComponents
open LogicUnity.CrossRepo.RnGeneralCoreHierarchy (strict_higher_incoming_rowM)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Divisibility Laws (Carlson §8) -/

section DivisibilityLaws

variable {rows : Rows}

private theorem kappa_pos_of_inf_addIndecomp (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    0 < kappaVal rows α := by
  have h1 := (kappaVal_add_indecomp_iff hR (zero_lt_one.trans h1α) hα).2 hInd
  exact h1.1

private theorem kappa_isSuccLimit_of_inf_addIndecomp (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    IsSuccLimit (kappaVal rows α) := by
  have hκInd := (kappaVal_add_indecomp_iff hR (zero_lt_one.trans h1α) hα).2 hInd
  have h1κ : (1 : O) < kappaVal rows α := by
    rw [← kappaVal_one hR]
    exact kappaVal_strictMono hR h1α hα
  obtain ⟨β, hβ⟩ := addIndecomp_iff_exists_opow.1 hκInd
  have hβ0 : 0 < β := by
    by_contra h0
    have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    rw [h0', Ordinal.opow_zero] at hβ
    exact h1κ.ne hβ.symm
  rw [hβ]
  exact isSuccLimit_omega0_opow hβ0

private theorem mul_le_of_lt_mul_succ {κ q q' : O} (h : κ * q < κ * (q' + 1)) :
    q ≤ q' := by
  by_contra hgt
  have hle : q' + 1 ≤ q := Order.add_one_le_of_lt (lt_of_not_ge hgt)
  exact h.not_ge (mul_le_mul_right hle κ)

private theorem lt_of_mul_add_lt_mul {κ q q' r : O} (h : κ * q' + r < κ * q) : q' < q := by
  by_contra hge
  have hle : κ * q ≤ κ * q' := mul_le_mul_right (not_lt.1 hge) κ
  exact h.not_ge (hle.trans le_self_add)

private theorem le_mul_of_dvd_lt_add {κ q x : O} (hd : κ ∣ x)
    (hlt : x < κ * q + κ) : x ≤ κ * q := by
  rcases hd with ⟨q', rfl⟩
  rw [← mul_add_one] at hlt
  exact mul_le_mul_right (mul_le_of_lt_mul_succ hlt) κ

private theorem dvd_sSup {κ : O} (hκ : 0 < κ) {S : Set O} (hS : S.Nonempty) (hbdd : BddAbove S)
    (hd : ∀ x ∈ S, κ ∣ x) : κ ∣ sSup S := by
  set μ := sSup S
  let q := μ / κ
  let r := μ % κ
  have hdiv : κ * q + r = μ := Ordinal.div_add_mod μ κ
  have hr : r < κ := Ordinal.mod_lt μ hκ.ne'
  rcases eq_zero_or_pos r with hr0 | hr0
  · refine ⟨q, ?_⟩
    rw [← hdiv, hr0, add_zero]
  · exfalso
    have hlt : κ * q < μ := by
      rw [← hdiv]
      exact lt_add_of_pos_right (κ * q) hr0
    have hex : ∃ x ∈ S, κ * q < x := by
      by_contra hno
      push Not at hno
      exact hlt.not_ge (csSup_le hS hno)
    obtain ⟨x, hxS, hqx⟩ := hex
    have hx_lt : x < κ * q + κ :=
      (le_csSup hbdd hxS).trans_lt (show μ < κ * q + κ by rw [← hdiv]; exact (add_lt_add_iff_left _).2 hr)
    exact hqx.not_ge (le_mul_of_dvd_lt_add (hd x hxS) hx_lt)

/-- **Divisibility Claim 1 (Upward preservation along `rows 2`):**
If `κ_α ∣ δ` and `rows 2 δ δ'`, then `κ_α ∣ δ'`. -/
theorem dvd_of_rowTwo_dvd (hR : presents (· ≤ 2) false rows) {α δ δ' : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hd : kappaVal rows α ∣ δ) (h2 : rows 2 δ δ') :
    kappaVal rows α ∣ δ' := by
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  rcases hd with ⟨q, rfl⟩
  let q' := δ' / κ
  let r := δ' % κ
  have hdiv : κ * q' + r = δ' := Ordinal.div_add_mod δ' κ
  have hr : r < κ := Ordinal.mod_lt δ' hκ0.ne'
  rcases eq_zero_or_pos r with hr0 | hr0
  · exact ⟨q', by rw [← hdiv, hr0, add_zero]⟩
  · exfalso
    have hle : κ * q ≤ δ' := rows_le hR (by decide) h2
    have hqq' : q ≤ q' := by
      apply mul_le_of_lt_mul_succ
      calc κ * q ≤ δ' := hle
        _ = κ * q' + r := hdiv.symm
        _ < κ * q' + κ := (add_lt_add_iff_left _).2 hr
        _ = κ * (q' + 1) := by rw [mul_add_one]
    have hδ_le : κ * q ≤ κ * q' := mul_le_mul_right hqq' κ
    exact smallInterval_noRow2Across hR h1α hα hInd q' (κ * q) hδ_le δ'
      (by rw [← hdiv]; exact lt_add_of_pos_right _ hr0)
      (by rw [← hdiv]; exact (add_lt_add_iff_left _).2 hr) h2

/-- **Divisibility Claim 2 (Downward preservation along `rows 1`):**
If `κ_α ∣ δ` and `rows 1 δ' δ`, then `κ_α ∣ δ'`. -/
theorem dvd_of_rowOne_dvd (hR : presents (· ≤ 2) false rows) {α δ δ' : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hd : kappaVal rows α ∣ δ) (h1 : rows 1 δ' δ) :
    kappaVal rows α ∣ δ' := by
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  rcases hd with ⟨q, rfl⟩
  let q' := δ' / κ
  let r := δ' % κ
  have hdiv : κ * q' + r = δ' := Ordinal.div_add_mod δ' κ
  have hr : r < κ := Ordinal.mod_lt δ' hκ0.ne'
  rcases eq_zero_or_pos r with hr0 | hr0
  · exact ⟨q', by rw [← hdiv, hr0, add_zero]⟩
  · exfalso
    have hle : κ * q' + r ≤ κ * q := hdiv ▸ rows_le hR (by decide) h1
    have hq'_lt : q' < q := by
      by_contra hge
      have h1' : κ * q ≤ κ * q' := mul_le_mul_right (not_lt.1 hge) κ
      exact (lt_add_of_pos_right (κ * q') hr0).not_ge (hle.trans h1')
    have hq'1 : κ * q' + κ ≤ κ * q := by
      rw [← mul_add_one]
      exact mul_le_mul_right (Order.add_one_le_of_lt hq'_lt) κ
    have hbet : rows 1 (κ * q' + r) (κ * q' + κ) :=
      (laws hR).between (hdiv ▸ h1) ((add_le_add_iff_left _).2 hr.le) hq'1
    have hrκ : rows 1 r κ :=
      (smallInterval_recurrence hR h1α hα hInd q' r κ hr0 hr.le le_rfl).1.1 hbet
    exact (kappaVal_spec hR hα).1 r hr hrκ

end DivisibilityLaws

/-! ### 2. Carlson Lemma 8.3: `lh₁(ν) = lh₁(κ_α)` for `ν ∈ I_α` with `κ_α ∣ ν` and `MinK rows 2 ν` -/

section Lemma83

variable {rows : Rows}

private theorem inScope_mono : ∀ (p : Mx) {m n : ℕ}, p.inScope m → m ≤ n → p.inScope n
  | .eqn _ _, _, _, ⟨h1, h2⟩, hmn => ⟨h1.trans_le hmn, h2.trans_le hmn⟩
  | .le _ _, _, _, ⟨h1, h2⟩, hmn => ⟨h1.trans_le hmn, h2.trans_le hmn⟩
  | .row _ _ _, _, _, ⟨h1, h2⟩, hmn => ⟨h1.trans_le hmn, h2.trans_le hmn⟩
  | .add _ _ _, _, _, ⟨h1, h2, h3⟩, hmn => ⟨h1.trans_le hmn, h2.trans_le hmn, h3.trans_le hmn⟩
  | .neg p, _, _, h, hmn => inScope_mono p h hmn
  | .conj p q, _, _, ⟨h1, h2⟩, hmn => ⟨inScope_mono p h1 hmn, inScope_mono q h2 hmn⟩

private lemma exists_fin_bound_low (hR : presents (· ≤ 2) false rows) {ν : O} (hν0 : 0 < ν)
    {N : ℕ} (E : ℕ → O) :
    ∃ M < ν, ∀ i < N, E i < ν →
      E i ≤ M ∧ (¬ rows 1 (E i) ν → ∀ z, M < z → ¬ rows 1 (E i) z) := by
  induction N with
  | zero => exact ⟨0, hν0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨M₀, hM₀ν, hM₀⟩ := ih
    by_cases hk : E k < ν
    · by_cases hr : rows 1 (E k) ν
      · refine ⟨max M₀ (E k), max_lt hM₀ν hk, fun i hi hEi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · obtain ⟨h1, h2⟩ := hM₀ i hlt hEi
          exact ⟨h1.trans (le_max_left _ _), fun hnr z hz =>
            h2 hnr z ((le_max_left _ _).trans_lt hz)⟩
        · exact ⟨le_max_right _ _, fun hnr => absurd hr hnr⟩
      · have hbdd : BoundedReach (rows 1) (E k) := ⟨ν, hk, hr⟩
        obtain ⟨H, hH⟩ := exists_isLh (laws hR) (closed hR) hbdd
        have hHν : H < ν := by
          by_contra hge
          exact hr ((laws hR).between hH.1 hk.le (not_lt.1 hge))
        have hEkH : E k ≤ H := rows_le hR (by decide) hH.1
        refine ⟨max M₀ H, max_lt hM₀ν hHν, fun i hi hEi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · obtain ⟨h1, h2⟩ := hM₀ i hlt hEi
          exact ⟨h1.trans (le_max_left _ _), fun hnr z hz =>
            h2 hnr z ((le_max_left _ _).trans_lt hz)⟩
        · exact ⟨hEkH.trans (le_max_right _ _), fun _ z hz hrz =>
            ((le_max_right _ _).trans_lt hz).not_ge (hH.2 hrz)⟩
    · refine ⟨M₀, hM₀ν, fun i hi hEi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact hM₀ i hlt hEi
      · exact absurd hEi hk

/-- **Carlson (2016) Part I, Lemma 8.3 (`ρ = 1`):**
If `α < canonicalAnswer 2` is infinite additively indecomposable, `ν ∈ CompI rows α`,
`κ_α ∣ ν`, and `MinK rows 2 ν`, then `IsLh (rows 1) ν (lhVal α)`. -/
theorem isLh_rowOne_eq_lhVal_of_dvd_min2 (hR : presents (· ≤ 2) false rows) {α ν : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hνI : ν ∈ CompI rows α) (hνdvd : kappaVal rows α ∣ ν) (hνmin : MinK rows 2 ν) :
    IsLh (rows 1) ν (lhVal α) := by
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hκlim : IsSuccLimit κ := kappa_isSuccLimit_of_inf_addIndecomp hR h1α hα hInd
  have hν0 : 0 < ν := hκ0.trans_le hνI.1
  have hupper : ∀ y, rows 1 ν y → y ≤ lhVal α := by
    intro y hy
    have hκν : rows 1 κ ν :=
      (laws hR).between (kappaVal_spec hR hα).2.1.1 hνI.1 hνI.2
    exact (kappaVal_spec hR hα).2.1.2 ((laws hR).trans hκν hy)
  refine ⟨?_, hupper⟩
  -- Prove `rows 1 ν ξ` for all `ξ ∈ [ν, lhVal α]` by well-founded induction on `ξ`.
  have hstep : ∀ ξ : O, ν ≤ ξ → ξ ≤ lhVal α → rows 1 ν ξ := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro hνξ hξlh
      rcases eq_or_lt_of_le hνξ with rfl | hνlt
      · exact rows_refl hR (by decide) (by decide) ν
      · by_cases hlim : IsSuccLimit ξ
        · let S : Set O := Set.Ico ν ξ
          have hSne : S.Nonempty := ⟨ν, le_rfl, hνlt⟩
          have hSbdd : BddAbove S := ⟨ξ, fun _ hy => hy.2.le⟩
          have hSsup : sSup S = ξ := by
            apply le_antisymm (csSup_le hSne fun _ hy => hy.2.le)
            by_contra hlt
            have hlt' : sSup S < ξ := lt_of_not_ge hlt
            have hmem : max ν (sSup S) + 1 ∈ S :=
              ⟨le_self_add.trans' (le_max_left _ _),
               hlim.succ_lt (max_lt hνlt hlt')⟩
            have hgt : sSup S < max ν (sSup S) + 1 :=
              (le_max_right ν (sSup S)).trans_lt (lt_add_one _)
            exact hgt.not_ge (le_csSup hSbdd hmem)
          rw [← hSsup]
          exact rowOne_closed_right hR (by decide) hSne hSbdd
            (fun y hy => ih y hy.2 hy.1 (hy.2.le.trans hξlh))
        · -- Successor case: `ξ = η + 1` with `ν ≤ η < ξ`.
          obtain ⟨η, rfl⟩ : ∃ η, ξ = η + 1 := by
            by_contra hno
            apply hlim
            refine ⟨not_isMin_iff.2 ⟨0, hν0.trans hνlt⟩, fun b hcov => hno ⟨b, ?_⟩⟩
            rw [← Order.succ_eq_add_one]
            exact (Order.succ_eq_of_covBy hcov).symm
          have hνη : ν ≤ η := Order.le_of_lt_add_one hνlt
          have hIH : ∀ z, ν ≤ z → z ≤ η → rows 1 ν z :=
            fun z h1 h2 => ih z (h2.trans_lt (lt_add_one η)) h1 (h2.trans (le_self_add.trans hξlh))
          -- Prove `rows 1 ν (η + 1)` directly from `presents`.
          refine (hR.2 1 one_pos (by decide) ν (η + 1)).2 ⟨hνξ, fun blocks hlen n p hs v hv => ?_⟩
          rcases blocks with _ | ⟨m, bs⟩
          · exact Iff.rfl
          · have hbs : bs = [] := by
              cases bs with
              | nil => rfl
              | cons _ _ => simp at hlen
            subst hbs
            constructor
            · rintro ⟨w, hw, hev⟩
              exact ⟨w, fun j => (hw j).trans hνlt, hev⟩
            · rintro ⟨w, hw, hev⟩
              rcases Nat.eq_zero_or_pos m with rfl | hm
              · exact ⟨w, fun j => Fin.elim0 j, hev⟩
              · -- Uniform finite-sup reflection below `ν`.
                let E : ℕ → O := push m w v
                obtain ⟨M, hMν, hM⟩ := exists_fin_bound_low hR hν0 (N := m + n) E
                rcases hνdvd with ⟨q, hνq⟩
                let q' := M / κ
                let r := M % κ
                have hdiv : κ * q' + r = M := Ordinal.div_add_mod M κ
                have hrκ : r < κ := Ordinal.mod_lt M hκ0.ne'
                have hq'_lt : q' < q :=
                  lt_of_mul_add_lt_mul (hdiv.symm ▸ hνq ▸ hMν)
                have hκq'1_le : κ * q' + κ ≤ ν := by
                  rw [← mul_add_one, hνq]
                  exact mul_le_mul_right (Order.add_one_le_of_lt hq'_lt) κ
                -- Build `w_hi : Fin m → O` all strictly in `(r, η + 1)` matching `w` on high indices.
                let w_hi : Fin m → O := fun j => if w j < ν then r + 1 else w j
                have hwhi_gt : ∀ j, r < w_hi j := by
                  intro j
                  dsimp only [w_hi]
                  split_ifs with hj
                  · exact lt_add_one r
                  · exact hrκ.trans_le (hνI.1.trans (not_lt.1 hj))
                have hwhi_lt : ∀ j, w_hi j < η + 1 := by
                  intro j
                  dsimp only [w_hi]
                  split_ifs with hj
                  · exact (hκlim.succ_lt hrκ).trans_le (hνI.1.trans hνξ)
                  · exact hw j
                -- Reflect `diag(w_hi) ∧ ∀ j, r < z j` from `η + 1` down to `κ` via `rows 1 κ (η + 1)`.
                let u_hi : ℕ → O := push m w_hi (fun _ => 0)
                let p_gt : Mx := RnSerialCalibration.conjL
                  ((List.finRange m).map fun t => .neg (.le t.val m))
                let P : Mx := .conj (diag (tbl rows m u_hi)) p_gt
                have hP_scope : P.inScope (m + 1) := by
                  refine ⟨inScope_mono _ (diag_scope hm _) (by omega), ?_⟩
                  apply RnSerialCalibration.conjL_scope (by omega)
                  intro q₀ hq₀
                  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hq₀
                  exact ⟨by omega, by omega⟩
                have hκ_r1 : rows 1 κ (η + 1) :=
                  (laws hR).between (kappaVal_spec hR hα).2.1.1 (hνI.1.trans hνξ) hξlh
                have hsig_top : sigma rows (· ≤ 2) false (η + 1) (.neg P) [m] (fun _ => r) := by
                  refine ⟨w_hi, hwhi_lt, ?_⟩
                  change ¬ ¬ (ev rows (diag (tbl rows m u_hi)) (push m w_hi (fun _ => r)) ∧
                    ev rows p_gt (push m w_hi (fun _ => r)))
                  rw [not_not]
                  refine ⟨?_, ?_⟩
                  · rw [eval_congr_eq hR _ (diag_scope hm _) (w := u_hi)
                      (fun i hi => by simp [u_hi, push_lt _ _ hi])]
                    exact (ev_diag _ _).2 rfl
                  · rw [RnSerialCalibration.ev_conjL]
                    intro q₀ hq₀
                    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hq₀
                    change ¬ (push m w_hi (fun _ => r) t.val ≤ push m w_hi (fun _ => r) m)
                    rw [push_lt w_hi _ t.isLt, push_ge w_hi _ le_rfl]
                    exact not_le.2 (hwhi_gt t)
                have hsig_κ := (((hR.2 1 one_pos (by decide) κ (η + 1)).1 hκ_r1).2
                  [m] le_rfl 1 (.neg P) (by simpa [OriginalProblems.Patterns.Matrix.inScope] using hP_scope)
                  (fun _ => r) (fun _ _ => hrκ)).2 hsig_top
                obtain ⟨y, hy_lt, hev_y⟩ := hsig_κ
                have hev_y' := not_not.1 hev_y
                have hy_gt : ∀ j : Fin m, r < y j := by
                  intro j
                  have hq₀ := (RnSerialCalibration.ev_conjL (rows := rows) _ _).1 hev_y'.2
                    (.neg (.le j.val m)) (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
                  change ¬ (push m y (fun _ => r) j.val ≤ push m y (fun _ => r) m) at hq₀
                  rw [push_lt y _ j.isLt, push_ge y _ le_rfl] at hq₀
                  exact lt_of_not_ge hq₀
                have hST_y : SameType rows m (push m y (fun _ => 0)) u_hi := by
                  have hdiag : ev rows (diag (tbl rows m u_hi)) (push m y (fun _ => 0)) :=
                    (eval_congr_eq hR _ (diag_scope hm _) (w := push m y (fun _ => r))
                      (fun i hi => by simp [push_lt _ _ hi])).2 hev_y'.1
                  exact RnSerialCalibration.sameType_of_tbl ((ev_diag _ _).1 hdiag)
                -- Define `w' j := if w j < ν then w j else κ * q' + y j`.
                let w' : Fin m → O := fun j => if w j < ν then w j else κ * q' + y j
                have hw'_lt : ∀ j, w' j < ν := by
                  intro j
                  dsimp only [w']
                  split_ifs with hj
                  · exact hj
                  · exact ((add_lt_add_iff_left _).2 (hy_lt j)).trans_le hκq'1_le
                refine ⟨w', hw'_lt, ?_⟩
                -- Show `SameType rows (m + n) (push m w' v) (push m w v)`.
                let E' : ℕ → O := push m w' v
                have hlow_eq : ∀ i < m + n, E i < ν → E' i = E i := by
                  intro i hi hEi
                  by_cases him : i < m
                  · simp only [E, E', push_lt _ _ him, w'] at hEi ⊢
                    rw [if_pos hEi]
                  · simp only [E, E', push_ge _ _ (not_lt.1 him)]
                have hhigh_eq : ∀ i < m + n, ¬ E i < ν →
                    ∃ hi' : i < m, E i = w ⟨i, hi'⟩ ∧ E' i = κ * q' + y ⟨i, hi'⟩ ∧
                      ν ≤ E i ∧ E i ≤ η ∧ M < E' i ∧ E' i < ν := by
                  intro i hi hEi
                  have him : i < m := by
                    by_contra hge
                    have hvi : E i = v (i - m) := by simp [E, push_ge _ _ (not_lt.1 hge)]
                    exact hEi (hvi ▸ hv (i - m) (by omega))
                  refine ⟨him, by simp [E, push_lt _ _ him], ?_, not_lt.1 hEi, ?_, ?_, ?_⟩
                  · simp only [E', push_lt _ _ him, w']
                    rw [if_neg (by simpa [E, push_lt _ _ him] using hEi)]
                  · exact Order.le_of_lt_add_one (by simpa [E, push_lt _ _ him] using hw ⟨i, him⟩)
                  · simp only [E', push_lt _ _ him, w']
                    rw [if_neg (by simpa [E, push_lt _ _ him] using hEi), ← hdiv]
                    exact (add_lt_add_iff_left _).2 (hy_gt ⟨i, him⟩)
                  · simp only [E', push_lt _ _ him]
                    exact hw'_lt ⟨i, him⟩
                have hST : SameType rows (m + n) E' E := by
                  apply sameType_of_rows
                  intro i hi j hj
                  by_cases hli : E i < ν <;> by_cases hlj : E j < ν
                  · rw [hlow_eq i hi hli, hlow_eq j hj hlj]
                    exact ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
                  · obtain ⟨hjm, hEjw, hE'j, hνEj, hEjη, hME'j, hE'jν⟩ := hhigh_eq j hj hlj
                    obtain ⟨hEiM, hEi_nr⟩ := hM i hi hli
                    have heq_i : E' i = E i := hlow_eq i hi hli
                    have hlt' : E' i < E' j := heq_i.symm ▸ hEiM.trans_lt hME'j
                    have hlt : E i < E j := hli.trans_le hνEj
                    refine ⟨iff_of_true hlt'.le hlt.le, fun k hk => ?_⟩
                    rcases hk with rfl | rfl
                    · rw [heq_i]
                      by_cases hr1 : rows 1 (E i) ν
                      · refine iff_of_true ?_ ((laws hR).trans hr1 (hIH (E j) hνEj hEjη))
                        exact (laws hR).between hr1 (hEiM.trans hME'j.le) hE'jν.le
                      · exact iff_of_false (hEi_nr hr1 (E' j) hME'j)
                          (fun h => hr1 ((laws hR).between h hli.le hνEj))
                    · refine iff_of_false ?_ ?_
                      · intro h2'
                        rw [heq_i] at h2'
                        by_cases hr1 : rows 1 (E i) ν
                        · have hEidvd : κ ∣ E i :=
                            dvd_of_rowOne_dvd hR h1α hα hInd ⟨q, hνq⟩ hr1
                          have hEi_le_κq' : E i ≤ κ * q' :=
                            le_mul_of_dvd_lt_add hEidvd
                              (hEiM.trans_lt (by rw [← hdiv]; exact (add_lt_add_iff_left _).2 hrκ))
                          rw [hE'j] at h2'
                          exact smallInterval_noRow2Across hR h1α hα hInd q' (E i) hEi_le_κq'
                            (κ * q' + y ⟨j, hjm⟩)
                            (lt_add_of_pos_right _ ((zero_le.trans_lt (hy_gt ⟨j, hjm⟩))))
                            ((add_lt_add_iff_left _).2 (hy_lt ⟨j, hjm⟩)) h2'
                        · exact hEi_nr hr1 (E' j) hME'j (rows2_rows1 hR h2')
                      · intro h2
                        exact hνmin (E i) hli
                          (row_succ_respects hR one_pos (by decide) (by decide) hli.le h2
                            (hIH (E j) hνEj hEjη))
                  · obtain ⟨him, hEiw, hE'i, hνEi, hEiη, hME'i, hE'iν⟩ := hhigh_eq i hi hli
                    obtain ⟨hEjM, _⟩ := hM j hj hlj
                    have heq_j : E' j = E j := hlow_eq j hj hlj
                    have hlt' : E' j < E' i := heq_j.symm ▸ hEjM.trans_lt hME'i
                    have hlt : E j < E i := hlj.trans_le hνEi
                    refine ⟨iff_of_false (not_le.2 hlt') (not_le.2 hlt), fun k hk => ?_⟩
                    exact iff_of_false
                      (fun h => hlt'.not_ge (rows_le hR (by omega) h))
                      (fun h => hlt.not_ge (rows_le hR (by omega) h))
                  · obtain ⟨him, hEiw, hE'i, _, _, _, _⟩ := hhigh_eq i hi hli
                    obtain ⟨hjm, hEjw, hE'j, _, _, _, _⟩ := hhigh_eq j hj hlj
                    have hSTij := hST_y i him j hjm
                    have hwi_eq : u_hi i = E i := by
                      simp only [u_hi, push_lt _ _ him, w_hi, hEiw]
                      rw [if_neg (by simpa [hEiw] using hli)]
                    have hwj_eq : u_hi j = E j := by
                      simp only [u_hi, push_lt _ _ hjm, w_hi, hEjw]
                      rw [if_neg (by simpa [hEjw] using hlj)]
                    simp only [push_lt _ _ him, push_lt _ _ hjm, hwi_eq, hwj_eq] at hSTij
                    rw [hE'i, hE'j, add_le_add_iff_left]
                    refine ⟨hSTij.1, fun k hk => ?_⟩
                    by_cases hle : y ⟨i, him⟩ ≤ y ⟨j, hjm⟩
                    · have hrec := smallInterval_recurrence hR h1α hα hInd q'
                        (y ⟨i, him⟩) (y ⟨j, hjm⟩) (zero_le.trans_lt (hy_gt ⟨i, him⟩)) hle
                        (hy_lt ⟨j, hjm⟩).le
                      rcases hk with rfl | rfl
                      · exact hrec.1.trans hSTij.2.1
                      · exact hrec.2.trans hSTij.2.2
                    · have hle' : ¬ E i ≤ E j := fun h => hle (hSTij.1.2 h)
                      exact iff_of_false
                        (fun h => hle ((add_le_add_iff_left _).1 (rows_le hR (by omega) h)))
                        (fun h => hle' (rows_le hR (by omega) h))
                exact fun h => hev ((RnSerialCalibration.eval_congr hR p (m + n) E' E (by simpa using hs) hST).1 h)
  exact hstep (lhVal α) hνI.2 le_rfl

end Lemma83

/-! ### 3. Carlson Lemma 8.4: Closedness and Maximum of `NuSet` -/

section Lemma84

variable {rows : Rows}

/-- The set of `≤₂`-minimal multiples of `κ_α` inside `I_α = [κ_α, lh(κ_α)]`. -/
def NuSet (rows : Rows) (α : O) : Set O :=
  {ν : O | ν ∈ CompI rows α ∧ kappaVal rows α ∣ ν ∧ MinK rows 2 ν}

theorem kappaVal_mem_nuSet (hR : presents (· ≤ 2) false rows) {α : O}
    (hα : α < canonicalAnswer 2) :
    kappaVal rows α ∈ NuSet rows α :=
  ⟨⟨le_rfl, kappaVal_le_lhVal hR hα⟩, dvd_refl _,
   minK_of_minK_le hR (by decide) (by decide) (by decide) (kappaVal_spec hR hα).1⟩

theorem nuSet_nonempty (hR : presents (· ≤ 2) false rows) {α : O}
    (hα : α < canonicalAnswer 2) :
    (NuSet rows α).Nonempty :=
  ⟨kappaVal rows α, kappaVal_mem_nuSet hR hα⟩

theorem nuSet_bddAbove (rows : Rows) (α : O) : BddAbove (NuSet rows α) :=
  ⟨lhVal α, fun _ hν => hν.1.2⟩

/-- **Carlson (2016) Part I, Lemma 8.4 (`ρ = 1`):**
`NuSet rows α` is closed under nonempty suprema. -/
theorem nuSet_sSup_mem (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    {S : Set O} (hS : S.Nonempty) (hsub : S ⊆ NuSet rows α) :
    sSup S ∈ NuSet rows α := by
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hbdd : BddAbove S := (nuSet_bddAbove rows α).mono hsub
  have ⟨x₀, hx₀⟩ := hS
  have hI : sSup S ∈ CompI rows α :=
    ⟨(hsub hx₀).1.1.trans (le_csSup hbdd hx₀), csSup_le hS fun x hx => (hsub hx).1.2⟩
  have hdvd : κ ∣ sSup S := dvd_sSup hκ0 hS hbdd fun x hx => (hsub hx).2.1
  have hmin : MinK rows 2 (sSup S) := by
    intro δ hδ h2
    have hex : ∃ ν ∈ S, δ < ν := by
      by_contra hno
      push Not at hno
      exact hδ.not_ge (csSup_le hS hno)
    obtain ⟨ν, hνS, hδν⟩ := hex
    have hν := hsub hνS
    have hνlh : IsLh (rows 1) ν (lhVal α) :=
      isLh_rowOne_eq_lhVal_of_dvd_min2 hR h1α hα hInd hν.1 hν.2.1 hν.2.2
    have hνsup : rows 1 ν (sSup S) :=
      (laws hR).between hνlh.1 (le_csSup hbdd hνS) hI.2
    exact hν.2.2 δ hδν (row_succ_respects hR one_pos (by decide) (by decide) hδν.le h2 hνsup)
  exact ⟨hI, hdvd, hmin⟩

/-- Because `NuSet rows α` is nonempty, bounded above, and closed under `sSup`,
it contains its own maximum element `sSup (NuSet rows α)`. -/
theorem nuSet_max_mem (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    sSup (NuSet rows α) ∈ NuSet rows α :=
  nuSet_sSup_mem hR h1α hα hInd (nuSet_nonempty hR hα) Set.Subset.rfl

end Lemma84

/-! ### 4. Carlson Definition 8.5 & Lemma 8.6: `θ₂`, `μ_α`, `ν_{α,ξ}`, `lh₂`, `J_{α,ξ}`, and `J̄_{α,ξ}` -/

section Def85AndLemma86

variable {rows : Rows}

/-- Universe-0 order type of a bounded subset `S : Set O`, defined via `Ordinal.lift.{1, 0}`. -/
private theorem exists_lift_type_of_bddAbove {S : Set O} (hS : BddAbove S) :
    ∃ t : O, Ordinal.lift.{1, 0} t = Ordinal.type ((· < ·) : S → S → Prop) := by
  obtain ⟨B, hB⟩ := hS
  have hle : Ordinal.type ((· < ·) : S → S → Prop) ≤ Ordinal.lift.{1, 0} (B + 1) := by
    let f : ((· < ·) : S → S → Prop) ↪r ((· < ·) : Set.Iio (B + 1) → Set.Iio (B + 1) → Prop) :=
      { toFun := fun x => ⟨x.1, (hB x.2).trans_lt (lt_add_one B)⟩
        inj' := fun a b h => Subtype.ext (congrArg (fun z : Set.Iio (B + 1) => z.1) h)
        map_rel_iff' := Iff.rfl }
    calc Ordinal.type ((· < ·) : S → S → Prop)
        ≤ Ordinal.type ((· < ·) : Set.Iio (B + 1) → Set.Iio (B + 1) → Prop) :=
          Ordinal.type_le_iff'.2 ⟨f⟩
      _ = Ordinal.lift.{1, 0} (B + 1) := by
          simp [Ordinal.type_Iio_lt]
  exact Ordinal.mem_range_lift_of_le hle

private noncomputable def smallType (S : Set O) (hS : BddAbove S) : O :=
  Classical.choose (exists_lift_type_of_bddAbove hS)

private theorem lift_smallType (S : Set O) (hS : BddAbove S) :
    Ordinal.lift.{1, 0} (smallType S hS) = Ordinal.type ((· < ·) : S → S → Prop) :=
  Classical.choose_spec (exists_lift_type_of_bddAbove hS)

/-- The order type `θ₂(α)` of `NuSet rows α` (as an ordinal in `Ordinal.{0}`). -/
noncomputable def theta2 (rows : Rows) (α : O) : O :=
  smallType (NuSet rows α) (nuSet_bddAbove rows α)

/-- The index `μ_α` of the maximum element `sSup (NuSet rows α)` in `NuSet rows α`,
so that `theta2 rows α = muVal rows α + 1`. -/
noncomputable def muVal (rows : Rows) (α : O) : O :=
  smallType {ν : O | ν ∈ NuSet rows α ∧ ν < sSup (NuSet rows α)}
    ((nuSet_bddAbove rows α).mono fun _ h => h.1)

private theorem lift_theta2 (rows : Rows) (α : O) :
    Ordinal.lift.{1, 0} (theta2 rows α) =
      Ordinal.type ((· < ·) : NuSet rows α → NuSet rows α → Prop) :=
  lift_smallType (NuSet rows α) (nuSet_bddAbove rows α)

private theorem lift_muVal (rows : Rows) (α : O) :
    Ordinal.lift.{1, 0} (muVal rows α) =
      Ordinal.type ((· < ·) : {ν : O | ν ∈ NuSet rows α ∧ ν < sSup (NuSet rows α)} →
        {ν : O | ν ∈ NuSet rows α ∧ ν < sSup (NuSet rows α)} → Prop) :=
  lift_smallType _ _

/-- The increasing enumeration `ν_{α,ξ}` of `NuSet rows α` for `ξ < theta2 rows α`
(equivalently `ξ ≤ muVal rows α`). -/
noncomputable def nuVal (rows : Rows) (α : O) (ξ : O) : O :=
  if h : ξ < theta2 rows α then
    (Ordinal.enum ((· < ·) : NuSet rows α → NuSet rows α → Prop)
      ⟨Ordinal.lift.{1, 0} ξ, by rw [← lift_theta2]; exact Ordinal.lift_lt.2 h⟩).1
  else 0

/-- The `≤₂`-reach function `lh₂(x) = max₂(x) = sSup {y | rows 2 x y}`. -/
noncomputable def lh2 (rows : Rows) (x : O) : O :=
  sSup {y : O | rows 2 x y}

/-- The `≤₂`-block `J_{α,ξ} = [ν_{α,ξ}, lh₂(ν_{α,ξ})]`. -/
def blockJ (rows : Rows) (α ξ : O) : Set O :=
  Set.Icc (nuVal rows α ξ) (lh2 rows (nuVal rows α ξ))

/-- The extended `≤₂`-block `J̄_{α,ξ}`: `[ν_{α,ξ}, ν_{α,ξ+1})` for `ξ < μ_α`,
and `[ν_{α,μ_α}, lh(κ_α)]` for `ξ = μ_α`. -/
def blockJBar (rows : Rows) (α ξ : O) : Set O :=
  if ξ < muVal rows α then
    Set.Ico (nuVal rows α ξ) (nuVal rows α (ξ + 1))
  else
    Set.Icc (nuVal rows α ξ) (lhVal α)

/-- `lh2 rows x` satisfies `IsLhK rows 2 x (lh2 rows x)` whenever `rows 1 x ·` is bounded above. -/
theorem isLhK_two_lh2_of_bddAbove_rowOne (hR : presents (· ≤ 2) false rows) {x : O}
    (hbdd : BddAbove {y : O | rows 1 x y}) :
    IsLhK rows 2 x (lh2 rows x) := by
  obtain ⟨u, hu⟩ := exists_lh2_of_bddAbove_rowOne hR (by decide) (by decide) hbdd
  have heq : lh2 rows x = u := by
    apply le_antisymm
    · exact csSup_le ⟨x, rows_refl hR (by decide) (by decide) x⟩ (fun y hy => hu.2 y hy)
    · exact le_csSup ⟨u, fun y hy => hu.2 y hy⟩ hu.1
  rw [heq]; exact hu

theorem isLhK_two_lh2_of_mem_compI (hR : presents (· ≤ 2) false rows) {α x : O}
    (hα : α < canonicalAnswer 2) (hx : x ∈ CompI rows α) :
    IsLhK rows 2 x (lh2 rows x) := by
  refine isLhK_two_lh2_of_bddAbove_rowOne hR ⟨lhVal α, fun y hy => ?_⟩
  have hκx : rows 1 (kappaVal rows α) x :=
    (laws hR).between (kappaVal_spec hR hα).2.1.1 hx.1 hx.2
  exact (kappaVal_spec hR hα).2.1.2 ((laws hR).trans hκx hy)

/-- `theta2 rows α = muVal rows α + 1` (since `NuSet rows α` has a maximum element). -/
theorem theta2_eq_muVal_add_one (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    theta2 rows α = muVal rows α + 1 := by
  set M := sSup (NuSet rows α)
  have hM : M ∈ NuSet rows α := nuSet_max_mem hR h1α hα hInd
  have hle_M : ∀ x ∈ NuSet rows α, x ≤ M := fun x hx => le_csSup (nuSet_bddAbove rows α) hx
  let e : ((· < ·) : NuSet rows α → NuSet rows α → Prop) ≃r
      Sum.Lex ((· < ·) : {ν : O | ν ∈ NuSet rows α ∧ ν < M} → {ν : O | ν ∈ NuSet rows α ∧ ν < M} → Prop)
        (ULift.down.{1, 0} ⁻¹'o ((· < ·) : Fin 1 → Fin 1 → Prop)) :=
    { toFun := fun x =>
        if h : x.1 < M then Sum.inl ⟨x.1, x.2, h⟩ else Sum.inr (ULift.up.{1, 0} 0)
      invFun := fun s => match s with
        | Sum.inl y => ⟨y.1, y.2.1⟩
        | Sum.inr _ => ⟨M, hM⟩
      left_inv := fun x => by
        dsimp only
        split_ifs with h
        · rfl
        · exact Subtype.ext (le_antisymm (not_lt.1 h) (hle_M x.1 x.2))
      right_inv := fun s => by
        cases s with
        | inl y => dsimp only; rw [dif_pos y.2.2]
        | inr u =>
          rcases u with ⟨u⟩
          have hu : u = 0 := Subsingleton.elim u 0
          subst hu
          dsimp only; rw [dif_neg (lt_irrefl M)]
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_fn_mk]
        split_ifs with ha hb hb
        · exact ⟨fun h => by cases h with | inl h => exact h, fun h => Sum.Lex.inl h⟩
        · have hbM : b.1 = M := le_antisymm (hle_M b.1 b.2) (not_lt.1 hb)
          exact ⟨fun _ => show a.1 < b.1 by rw [hbM]; exact ha, fun _ => Sum.Lex.sep _ _⟩
        · have haM : a.1 = M := le_antisymm (hle_M a.1 a.2) (not_lt.1 ha)
          exact ⟨fun h => (by cases h), fun h => absurd (show a.1 < b.1 from h) (by rw [haM]; exact not_lt.2 (hle_M b.1 b.2))⟩
        · have haM : a.1 = M := le_antisymm (hle_M a.1 a.2) (not_lt.1 ha)
          have hbM : b.1 = M := le_antisymm (hle_M b.1 b.2) (not_lt.1 hb)
          exact ⟨fun h => by cases h with | inr h => exact absurd h (lt_irrefl _),
            fun h => absurd (show a.1 < b.1 from h) (by rw [haM, hbM]; exact lt_irrefl _)⟩ }
  have htype := Ordinal.type_eq.2 ⟨e⟩
  rw [Ordinal.type_sum_lex, Ordinal.type_ulift, Ordinal.type_fin, Nat.cast_one, Ordinal.lift_one] at htype
  apply Ordinal.lift_inj.{1, 0}.1
  rw [lift_theta2, Ordinal.lift_add, Ordinal.lift_one, lift_muVal]
  simpa [M] using htype

theorem lt_theta2_iff_le_muVal (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    ξ < theta2 rows α ↔ ξ ≤ muVal rows α := by
  rw [theta2_eq_muVal_add_one hR h1α hα hInd, Order.lt_add_one_iff]

theorem nuVal_mem_nuSet (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ ≤ muVal rows α) :
    nuVal rows α ξ ∈ NuSet rows α := by
  have hξ' : ξ < theta2 rows α := (lt_theta2_iff_le_muVal hR h1α hα hInd).2 hξ
  simp only [nuVal, dif_pos hξ']
  exact (Ordinal.enum ((· < ·) : NuSet rows α → NuSet rows α → Prop)
    ⟨Ordinal.lift.{1, 0} ξ, by rw [← lift_theta2]; exact Ordinal.lift_lt.2 hξ'⟩).2

theorem nuVal_lt_nuVal_iff (hR : presents (· ≤ 2) false rows) {α ξ η : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ ≤ muVal rows α) (hη : η ≤ muVal rows α) :
    nuVal rows α ξ < nuVal rows α η ↔ ξ < η := by
  have hξ' : ξ < theta2 rows α := (lt_theta2_iff_le_muVal hR h1α hα hInd).2 hξ
  have hη' : η < theta2 rows α := (lt_theta2_iff_le_muVal hR h1α hα hInd).2 hη
  simp only [nuVal, dif_pos hξ', dif_pos hη']
  change (Ordinal.enum ((· < ·) : NuSet rows α → NuSet rows α → Prop)
      ⟨Ordinal.lift.{1, 0} ξ, _⟩) <
    (Ordinal.enum ((· < ·) : NuSet rows α → NuSet rows α → Prop)
      ⟨Ordinal.lift.{1, 0} η, _⟩) ↔ ξ < η
  rw [Ordinal.enum_lt_enum (r := ((· < ·) : NuSet rows α → NuSet rows α → Prop))]
  exact Ordinal.lift_lt

theorem nuVal_le_nuVal_iff (hR : presents (· ≤ 2) false rows) {α ξ η : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ ≤ muVal rows α) (hη : η ≤ muVal rows α) :
    nuVal rows α ξ ≤ nuVal rows α η ↔ ξ ≤ η := by
  constructor
  · intro h; by_contra hgt
    exact h.not_gt ((nuVal_lt_nuVal_iff hR h1α hα hInd hη hξ).2 (lt_of_not_ge hgt))
  · intro h; rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact ((nuVal_lt_nuVal_iff hR h1α hα hInd hξ hη).2 hlt).le

theorem nuVal_surj (hR : presents (· ≤ 2) false rows) {α ν : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hν : ν ∈ NuSet rows α) :
    ∃ ξ ≤ muVal rows α, nuVal rows α ξ = ν := by
  let ξ₁ : Ordinal.{1} :=
    Ordinal.typein ((· < ·) : NuSet rows α → NuSet rows α → Prop) ⟨ν, hν⟩
  have hξ₁_lt : ξ₁ < Ordinal.lift.{1, 0} (theta2 rows α) := by
    rw [lift_theta2]
    exact Ordinal.typein_lt_type _ _
  obtain ⟨ξ, hξeq⟩ := Ordinal.mem_range_lift_of_le hξ₁_lt.le
  have hξ' : ξ < theta2 rows α := Ordinal.lift_lt.1 (hξeq.symm ▸ hξ₁_lt)
  refine ⟨ξ, (lt_theta2_iff_le_muVal hR h1α hα hInd).1 hξ', ?_⟩
  simp only [nuVal, dif_pos hξ']
  have hsub : (⟨Ordinal.lift.{1, 0} ξ, by rw [← lift_theta2]; exact Ordinal.lift_lt.2 hξ'⟩ :
      Set.Iio (Ordinal.type ((· < ·) : NuSet rows α → NuSet rows α → Prop))) =
      ⟨ξ₁, Ordinal.typein_lt_type _ _⟩ := Subtype.ext hξeq
  rw [hsub]
  exact congrArg Subtype.val
    (Ordinal.enum_typein ((· < ·) : NuSet rows α → NuSet rows α → Prop) ⟨ν, hν⟩)

theorem nuVal_muVal_eq_sSup (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    nuVal rows α (muVal rows α) = sSup (NuSet rows α) := by
  have hM := nuSet_max_mem hR h1α hα hInd
  obtain ⟨ξ, hξ, hξeq⟩ := nuVal_surj hR h1α hα hInd hM
  apply le_antisymm
  · exact le_csSup (nuSet_bddAbove rows α) (nuVal_mem_nuSet hR h1α hα hInd le_rfl)
  · rw [← hξeq]
    exact (nuVal_le_nuVal_iff hR h1α hα hInd hξ le_rfl).2 hξ

/-- **Lemma 8.6 (Limit continuity of `ν_{α,ξ}`):**
For a limit ordinal `ξ ≤ μ_α`, `nuVal rows α ξ = ⨆ η : Set.Iio ξ, nuVal rows α η.1`. -/
theorem nuVal_isLimit_eq_iSup (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hlim : IsSuccLimit ξ) (hξ : ξ ≤ muVal rows α) :
    nuVal rows α ξ = ⨆ η : Set.Iio ξ, nuVal rows α η.1 := by
  let S : Set O := {x | ∃ η < ξ, x = nuVal rows α η}
  have hSne : S.Nonempty := ⟨nuVal rows α 0, 0, hlim.bot_lt, rfl⟩
  have hSsub : S ⊆ NuSet rows α := by
    rintro _ ⟨η, hη, rfl⟩
    exact nuVal_mem_nuSet hR h1α hα hInd (hη.le.trans hξ)
  have hsup_mem : sSup S ∈ NuSet rows α := nuSet_sSup_mem hR h1α hα hInd hSne hSsub
  have hsup_eq_iSup : sSup S = ⨆ η : Set.Iio ξ, nuVal rows α η.1 := by
    have hbdd : BddAbove (Set.range fun η : Set.Iio ξ => nuVal rows α η.1) :=
      ⟨lhVal α, by rintro _ ⟨η, rfl⟩; exact (nuVal_mem_nuSet hR h1α hα hInd (η.2.le.trans hξ)).1.2⟩
    apply le_antisymm
    · refine csSup_le hSne ?_
      rintro _ ⟨η, hη, rfl⟩
      exact le_ciSup hbdd ⟨η, hη⟩
    · haveI : Nonempty (Set.Iio ξ) := ⟨⟨0, hlim.bot_lt⟩⟩
      refine ciSup_le ?_
      rintro ⟨η, hη⟩
      exact le_csSup ((nuSet_bddAbove rows α).mono hSsub) ⟨η, hη, rfl⟩
  rw [← hsup_eq_iSup]
  obtain ⟨ζ, hζ, hζeq⟩ := nuVal_surj hR h1α hα hInd hsup_mem
  have hle : sSup S ≤ nuVal rows α ξ := by
    refine csSup_le hSne ?_
    rintro _ ⟨η, hη, rfl⟩
    exact ((nuVal_lt_nuVal_iff hR h1α hα hInd (hη.le.trans hξ) hξ).2 hη).le
  have hζ_le_ξ : ζ ≤ ξ := (nuVal_le_nuVal_iff hR h1α hα hInd hζ hξ).1 (hζeq.symm ▸ hle)
  have hξ_le_ζ : ξ ≤ ζ := by
    by_contra hlt
    have hζlt : ζ < ξ := lt_of_not_ge hlt
    have hζ1 : ζ + 1 < ξ := hlim.succ_lt hζlt
    have hmem : nuVal rows α (ζ + 1) ∈ S := ⟨ζ + 1, hζ1, rfl⟩
    have h1 : nuVal rows α (ζ + 1) ≤ nuVal rows α ζ :=
      hζeq ▸ le_csSup ((nuSet_bddAbove rows α).mono hSsub) hmem
    exact (lt_add_one ζ).not_ge
      ((nuVal_le_nuVal_iff hR h1α hα hInd (hζ1.le.trans hξ) hζ).1 h1)
  rw [← hζeq, le_antisymm hζ_le_ξ hξ_le_ζ]

/-- **Lemma 8.6 (Part 1a):** `ν_{α,0} = κ_α`. -/
theorem nuVal_zero (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    nuVal rows α 0 = kappaVal rows α := by
  have hκ := kappaVal_mem_nuSet hR hα
  obtain ⟨ξ, hξ, hξeq⟩ := nuVal_surj hR h1α hα hInd hκ
  apply le_antisymm
  · rw [← hξeq]
    exact (nuVal_le_nuVal_iff hR h1α hα hInd zero_le hξ).2 zero_le
  · exact (nuVal_mem_nuSet hR h1α hα hInd zero_le).1.1

/-- **Lemma 8.6 (Part 1b):** `lh₂(ν_{α,0}) = lh₂(κ_α) = κ_α`. -/
theorem lh2_nuVal_zero (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    lh2 rows (nuVal rows α 0) = kappaVal rows α := by
  rw [nuVal_zero hR h1α hα hInd]
  have h1 := isLhK_two_lh2_of_mem_compI hR hα ⟨le_rfl, kappaVal_le_lhVal hR hα⟩
  have h2 := isLhK_two_self_of_min1 hR (by decide) (by decide) (kappaVal_spec hR hα).1
  exact h1.unique h2

/-- **Lemma 8.6 (Part 2):** `ν_{α,ξ} ≤ lh₂(ν_{α,ξ}) ≤ lh(κ_α)` and `κ_α ∣ lh₂(ν_{α,ξ})`. -/
theorem nuVal_le_lh2_le_lhVal (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ ≤ muVal rows α) :
    nuVal rows α ξ ≤ lh2 rows (nuVal rows α ξ) ∧
    lh2 rows (nuVal rows α ξ) ≤ lhVal α ∧
    kappaVal rows α ∣ lh2 rows (nuVal rows α ξ) := by
  have hν := nuVal_mem_nuSet hR h1α hα hInd hξ
  have hlh2 := isLhK_two_lh2_of_mem_compI hR hα hν.1
  have hlh1 := isLh_rowOne_eq_lhVal_of_dvd_min2 hR h1α hα hInd hν.1 hν.2.1 hν.2.2
  refine ⟨rows_le hR (by decide) hlh2.1, hlh1.2 (rows2_rows1 hR hlh2.1), ?_⟩
  exact dvd_of_rowTwo_dvd hR h1α hα hInd hν.2.1 hlh2.1

/-- **Lemma 8.6 (Part 3a):** For `ξ < μ_α`, `lh₂(ν_{α,ξ}) < ν_{α,ξ+1}`. -/
theorem lh2_lt_nuVal_succ (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ < muVal rows α) :
    lh2 rows (nuVal rows α ξ) < nuVal rows α (ξ + 1) := by
  have hξ1 : ξ + 1 ≤ muVal rows α := Order.add_one_le_of_lt hξ
  have hν := nuVal_mem_nuSet hR h1α hα hInd hξ.le
  have hν1 := nuVal_mem_nuSet hR h1α hα hInd hξ1
  have hlh2 := isLhK_two_lh2_of_mem_compI hR hα hν.1
  have hlh1_next := isLh_rowOne_eq_lhVal_of_dvd_min2 hR h1α hα hInd hν1.1 hν1.2.1 hν1.2.2
  by_contra hge
  have hle : nuVal rows α (ξ + 1) ≤ lh2 rows (nuVal rows α ξ) := not_lt.1 hge
  have hlt : nuVal rows α ξ < nuVal rows α (ξ + 1) :=
    (nuVal_lt_nuVal_iff hR h1α hα hInd hξ.le hξ1).2 (lt_add_one ξ)
  have hr1 : rows 1 (nuVal rows α (ξ + 1)) (lh2 rows (nuVal rows α ξ)) :=
    (laws hR).between hlh1_next.1 hle (nuVal_le_lh2_le_lhVal hR h1α hα hInd hξ.le).2.1
  have hr2 : rows 2 (nuVal rows α ξ) (nuVal rows α (ξ + 1)) :=
    row_succ_respects hR one_pos (by decide) (by decide) hlt.le hlh2.1 hr1
  exact hν1.2.2 (nuVal rows α ξ) hlt hr2

/-- Helper: if `x = lh2 (nuVal ξ) + κ ≤ lhVal α`, then `x ∈ NuSet rows α`. -/
private theorem lh2_add_kappa_mem_nuSet (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ ≤ muVal rows α)
    (hle_lh : lh2 rows (nuVal rows α ξ) + kappaVal rows α ≤ lhVal α) :
    lh2 rows (nuVal rows α ξ) + kappaVal rows α ∈ NuSet rows α := by
  set κ := kappaVal rows α
  set M := lh2 rows (nuVal rows α ξ)
  have hκ0 : 0 < κ := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hν := nuVal_mem_nuSet hR h1α hα hInd hξ
  obtain ⟨hνM, _, hMdvd⟩ := nuVal_le_lh2_le_lhVal hR h1α hα hInd hξ
  have hI : M + κ ∈ CompI rows α := ⟨hν.1.1.trans (hνM.trans le_self_add), hle_lh⟩
  have hdvd : κ ∣ M + κ := by
    rcases hMdvd with ⟨q, hq⟩
    exact ⟨q + 1, by change lh2 rows (nuVal rows α ξ) + κ = κ * (q + 1); rw [hq, mul_add_one]⟩
  have hmin : MinK rows 2 (M + κ) := by
    intro δ hδ h2
    have hδdvd : κ ∣ δ := dvd_of_rowOne_dvd hR h1α hα hInd hdvd (rows2_rows1 hR h2)
    have hδleM : δ ≤ M := by
      rcases hMdvd with ⟨q, hq⟩
      have hδ' : δ < κ * q + κ := by simpa [M, hq] using hδ
      exact (le_mul_of_dvd_lt_add hδdvd hδ').trans_eq hq.symm
    let ν' := rootK rows 2 δ
    have hν'δ : rows 2 ν' δ := rootK_mem hR (by decide) (by decide) δ
    have hν'top : rows 2 ν' (M + κ) := by
      have h1 := (hR.2 2 (by decide) (by decide) ν' δ).1 hν'δ
      have h2' := (hR.2 2 (by decide) (by decide) δ (M + κ)).1 h2
      exact (hR.2 2 (by decide) (by decide) ν' (M + κ)).2
        ⟨h1.1.trans h2'.1, fun b hl n p hs v hv =>
          (h1.2 b hl n p hs v hv).trans (h2'.2 b hl n p hs v fun i hi => (hv i hi).trans_le h1.1)⟩
    have hν'min : MinK rows 2 ν' := rootK_minK hR (by decide) (by decide) δ
    have hν'leδ : ν' ≤ δ := rootK_le_self hR (by decide) (by decide) δ
    have hκ_le_ν' : κ ≤ ν' := by
      by_contra hlt
      have h1 : rows 1 ν' κ :=
        (laws hR).between (rows2_rows1 hR hν'top) (not_le.1 hlt).le hI.1
      exact (kappaVal_spec hR hα).1 ν' (not_le.1 hlt) h1
    have hν'dvd : κ ∣ ν' := dvd_of_rowOne_dvd hR h1α hα hInd hδdvd (rows2_rows1 hR hν'δ)
    have hν'mem : ν' ∈ NuSet rows α :=
      ⟨⟨hκ_le_ν', hν'leδ.trans (hδleM.trans (le_self_add.trans hle_lh))⟩, hν'dvd, hν'min⟩
    obtain ⟨η, hη, hηeq⟩ := nuVal_surj hR h1α hα hInd hν'mem
    have hηleξ : η ≤ ξ := by
      by_contra hgt
      have hξlt : ξ < η := lt_of_not_ge hgt
      have hξ1 : ξ + 1 ≤ η := Order.add_one_le_of_lt hξlt
      have hltM := lh2_lt_nuVal_succ hR h1α hα hInd (hξlt.trans_le hη)
      have hle_ν' : nuVal rows α (ξ + 1) ≤ ν' :=
        hηeq ▸ (nuVal_le_nuVal_iff hR h1α hα hInd (hξ1.trans hη) hη).2 hξ1
      exact (hltM.trans_le hle_ν').not_ge (hν'leδ.trans hδleM)
    have hlh2_η : lh2 rows (nuVal rows α η) ≤ M := by
      rcases eq_or_lt_of_le hηleξ with rfl | hηlt
      · exact le_rfl
      · exact ((lh2_lt_nuVal_succ hR h1α hα hInd (hηlt.trans_le hξ)).le.trans
          ((nuVal_le_nuVal_iff hR h1α hα hInd (Order.add_one_le_of_lt hηlt |>.trans hξ) hξ).2
            (Order.add_one_le_of_lt hηlt))).trans hνM
    have hM_ge : M + κ ≤ lh2 rows (nuVal rows α η) :=
      (isLhK_two_lh2_of_mem_compI hR hα (nuVal_mem_nuSet hR h1α hα hInd hη).1).2 (M + κ)
        (hηeq.symm ▸ hν'top)
    exact (lt_add_of_pos_right M hκ0).not_ge (hM_ge.trans hlh2_η)
  exact ⟨hI, hdvd, hmin⟩

/-- **Lemma 8.6 (Part 4):** For `ξ < μ_α`, `ν_{α,ξ+1} = lh₂(ν_{α,ξ}) + κ_α`. -/
theorem nuVal_succ_eq_lh2_add_kappa (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ < muVal rows α) :
    nuVal rows α (ξ + 1) = lh2 rows (nuVal rows α ξ) + kappaVal rows α := by
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hξ1 : ξ + 1 ≤ muVal rows α := Order.add_one_le_of_lt hξ
  have hν1 := nuVal_mem_nuSet hR h1α hα hInd hξ1
  obtain ⟨_, _, hMdvd⟩ := nuVal_le_lh2_le_lhVal hR h1α hα hInd hξ.le
  have hlt := lh2_lt_nuVal_succ hR h1α hα hInd hξ
  have hle_next : lh2 rows (nuVal rows α ξ) + κ ≤ nuVal rows α (ξ + 1) := by
    rcases hMdvd with ⟨q₁, hq₁⟩
    rcases hν1.2.1 with ⟨q₂, hq₂⟩
    rw [hq₁, hq₂] at hlt ⊢
    have hqlt : q₁ < q₂ := by
      by_contra hge
      exact hlt.not_ge (mul_le_mul_right (not_lt.1 hge) κ)
    rw [← mul_add_one]
    exact mul_le_mul_right (Order.add_one_le_of_lt hqlt) κ
  have hmem := lh2_add_kappa_mem_nuSet hR h1α hα hInd hξ.le (hle_next.trans hν1.1.2)
  obtain ⟨ζ, hζ, hζeq⟩ := nuVal_surj hR h1α hα hInd hmem
  have hξ_lt_ζ : ξ < ζ := by
    refine (nuVal_lt_nuVal_iff hR h1α hα hInd hξ.le hζ).1 ?_
    rw [hζeq]
    exact (nuVal_le_lh2_le_lhVal hR h1α hα hInd hξ.le).1.trans_lt (lt_add_of_pos_right _ hκ0)
  have hζ_le_ξ1 : ζ ≤ ξ + 1 :=
    (nuVal_le_nuVal_iff hR h1α hα hInd hζ hξ1).1 (hζeq.symm ▸ hle_next)
  have hζeq_ξ1 : ζ = ξ + 1 := le_antisymm hζ_le_ξ1 (Order.add_one_le_of_lt hξ_lt_ζ)
  rw [← hζeq, hζeq_ξ1]

/-- **Lemma 8.6 (Part 3b at `μ_α`):** `lh(κ_α) < lh₂(ν_{α,μ_α}) + κ_α`. -/
theorem lhVal_lt_lh2_muVal_add_kappa (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    lhVal α < lh2 rows (nuVal rows α (muVal rows α)) + kappaVal rows α := by
  by_contra hge
  have hκ0 : 0 < kappaVal rows α := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hmem := lh2_add_kappa_mem_nuSet hR h1α hα hInd le_rfl (not_lt.1 hge)
  have hle_max : lh2 rows (nuVal rows α (muVal rows α)) + kappaVal rows α ≤ nuVal rows α (muVal rows α) := by
    conv_rhs => rw [nuVal_muVal_eq_sSup hR h1α hα hInd]
    exact le_csSup (nuSet_bddAbove rows α) hmem
  have hνle := (nuVal_le_lh2_le_lhVal hR h1α hα hInd le_rfl).1
  exact (lt_add_of_pos_right _ hκ0).not_ge (hle_max.trans hνle)

/-- **Lemma 8.6 (Part 5):** For `ξ < μ_α`, `lh₂(ν_{α,ξ+1}) = ν_{α,ξ+1}`. -/
theorem lh2_nuVal_succ_eq_self (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ < muVal rows α) :
    lh2 rows (nuVal rows α (ξ + 1)) = nuVal rows α (ξ + 1) := by
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hξ1 : ξ + 1 ≤ muVal rows α := Order.add_one_le_of_lt hξ
  have hν1 := nuVal_mem_nuSet hR h1α hα hInd hξ1
  have hlh2 := isLhK_two_lh2_of_mem_compI hR hα hν1.1
  have hle : nuVal rows α (ξ + 1) ≤ lh2 rows (nuVal rows α (ξ + 1)) :=
    rows_le hR (by decide) hlh2.1
  apply le_antisymm _ hle
  by_contra hgt
  have hlt : nuVal rows α (ξ + 1) < lh2 rows (nuVal rows α (ξ + 1)) := lt_of_not_ge hgt
  have hMlt := lh2_lt_nuVal_succ hR h1α hα hInd hξ
  obtain ⟨w, hw_lt, hMw, hr1w⟩ := strict_higher_incoming_rowM hR 1 le_rfl
    (fun r _ hr => by omega) (by decide) (by decide) hlt hlh2.1 (lh2 rows (nuVal rows α ξ)) hMlt
  have hwdvd : κ ∣ w := dvd_of_rowOne_dvd hR h1α hα hInd hν1.2.1 hr1w
  have hMdvd := (nuVal_le_lh2_le_lhVal hR h1α hα hInd hξ.le).2.2
  rw [nuVal_succ_eq_lh2_add_kappa hR h1α hα hInd hξ] at hw_lt
  rcases hMdvd with ⟨q, hq⟩
  rw [hq] at hw_lt hMw
  exact hMw.not_ge (le_mul_of_dvd_lt_add hwdvd hw_lt)

/-- **Lemma 8.6 (Part 6):** For `ξ ≤ μ_α`, `rows 2 (ν_{α,ξ}) δ ↔ δ ∈ J_{α,ξ} ∧ κ_α ∣ δ`. -/
theorem rowTwo_nuVal_iff_mem_blockJ_dvd (hR : presents (· ≤ 2) false rows) {α ξ δ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ ≤ muVal rows α) :
    rows 2 (nuVal rows α ξ) δ ↔ δ ∈ blockJ rows α ξ ∧ kappaVal rows α ∣ δ := by
  set κ := kappaVal rows α
  have hν := nuVal_mem_nuSet hR h1α hα hInd hξ
  have hlh2 := isLhK_two_lh2_of_mem_compI hR hα hν.1
  constructor
  · intro h2
    exact ⟨⟨rows_le hR (by decide) h2, hlh2.2 δ h2⟩,
      dvd_of_rowTwo_dvd hR h1α hα hInd hν.2.1 h2⟩
  · rintro ⟨⟨hνδ, hδM⟩, hδdvd⟩
    let ν' := rootK rows 2 δ
    have hν'δ : rows 2 ν' δ := rootK_mem hR (by decide) (by decide) δ
    have hν'min : MinK rows 2 ν' := rootK_minK hR (by decide) (by decide) δ
    have hν'leδ : ν' ≤ δ := rootK_le_self hR (by decide) (by decide) δ
    have hκ_le_ν' : κ ≤ ν' := by
      by_contra hlt
      have h1 : rows 1 ν' κ :=
        (laws hR).between (rows2_rows1 hR hν'δ) (not_le.1 hlt).le (hν.1.1.trans hνδ)
      exact (kappaVal_spec hR hα).1 ν' (not_le.1 hlt) h1
    have hν'dvd : κ ∣ ν' := dvd_of_rowOne_dvd hR h1α hα hInd hδdvd (rows2_rows1 hR hν'δ)
    have hν'mem : ν' ∈ NuSet rows α :=
      ⟨⟨hκ_le_ν', hν'leδ.trans (hδM.trans (nuVal_le_lh2_le_lhVal hR h1α hα hInd hξ).2.1)⟩,
        hν'dvd, hν'min⟩
    obtain ⟨η, hη, hηeq⟩ := nuVal_surj hR h1α hα hInd hν'mem
    have hη_eq_ξ : η = ξ := by
      rcases lt_trichotomy η ξ with hlt | rfl | hgt
      · exfalso
        have hMη := lh2_lt_nuVal_succ hR h1α hα hInd (hlt.trans_le hξ)
        have hle1 : nuVal rows α (η + 1) ≤ nuVal rows α ξ :=
          (nuVal_le_nuVal_iff hR h1α hα hInd (Order.add_one_le_of_lt hlt |>.trans hξ) hξ).2
            (Order.add_one_le_of_lt hlt)
        have hδ_le := (isLhK_two_lh2_of_mem_compI hR hα (nuVal_mem_nuSet hR h1α hα hInd hη).1).2
          δ (hηeq.symm ▸ hν'δ)
        exact (hMη.trans_le (hle1.trans hνδ)).not_ge hδ_le
      · rfl
      · exfalso
        have hMξ := lh2_lt_nuVal_succ hR h1α hα hInd (hgt.trans_le hη)
        have hle1 : nuVal rows α (ξ + 1) ≤ ν' :=
          hηeq ▸ (nuVal_le_nuVal_iff hR h1α hα hInd (Order.add_one_le_of_lt hgt |>.trans hη) hη).2
            (Order.add_one_le_of_lt hgt)
        exact (hMξ.trans_le (hle1.trans hν'leδ)).not_ge hδM
    rw [← hη_eq_ξ, hηeq]
    exact hν'δ

/-- **Lemma 8.6 (Parts 7–9): `J_{α,ξ} ⊆ J̄_{α,ξ}`, pairwise disjointness, and partition of `I_α`.** -/
theorem blockJ_subset_blockJBar (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ ≤ muVal rows α) :
    blockJ rows α ξ ⊆ blockJBar rows α ξ := by
  intro x hx
  unfold blockJBar
  split_ifs with hlt
  · exact ⟨hx.1, hx.2.trans_lt (lh2_lt_nuVal_succ hR h1α hα hInd hlt)⟩
  · exact ⟨hx.1, hx.2.trans (nuVal_le_lh2_le_lhVal hR h1α hα hInd hξ).2.1⟩

theorem blockJBar_disjoint (hR : presents (· ≤ 2) false rows) {α ξ η : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ ≤ muVal rows α) (hη : η ≤ muVal rows α) (hne : ξ ≠ η) :
    Disjoint (blockJBar rows α ξ) (blockJBar rows α η) := by
  rw [Set.disjoint_left]
  intro x hxξ hxη
  wlog hlt : ξ < η generalizing ξ η
  · exact this hη hξ hne.symm hxη hxξ (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  have hξlt : ξ < muVal rows α := hlt.trans_le hη
  unfold blockJBar at hxξ hxη
  rw [if_pos hξlt] at hxξ
  have hle_next : nuVal rows α (ξ + 1) ≤ nuVal rows α η :=
    (nuVal_le_nuVal_iff hR h1α hα hInd (Order.add_one_le_of_lt hlt |>.trans hη) hη).2
      (Order.add_one_le_of_lt hlt)
  have hη_le_x : nuVal rows α η ≤ x := by
    split_ifs at hxη with hηlt <;> exact hxη.1
  exact hxξ.2.not_ge (hle_next.trans hη_le_x)

theorem mem_compI_iff_exists_blockJBar (hR : presents (· ≤ 2) false rows) {α x : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    x ∈ CompI rows α ↔ ∃ ξ ≤ muVal rows α, x ∈ blockJBar rows α ξ := by
  constructor
  · intro hx
    let S : Set O := {ν ∈ NuSet rows α | ν ≤ x}
    have hSne : S.Nonempty := ⟨kappaVal rows α, kappaVal_mem_nuSet hR hα, hx.1⟩
    have hSsub : S ⊆ NuSet rows α := fun _ h => h.1
    have hsup_mem : sSup S ∈ NuSet rows α := nuSet_sSup_mem hR h1α hα hInd hSne hSsub
    have hsup_le : sSup S ≤ x := csSup_le hSne fun _ h => h.2
    obtain ⟨ξ, hξ, hξeq⟩ := nuVal_surj hR h1α hα hInd hsup_mem
    refine ⟨ξ, hξ, ?_⟩
    unfold blockJBar
    split_ifs with hξlt
    · refine ⟨hξeq.symm ▸ hsup_le, ?_⟩
      by_contra hge
      have hmem : nuVal rows α (ξ + 1) ∈ S :=
        ⟨nuVal_mem_nuSet hR h1α hα hInd (Order.add_one_le_of_lt hξlt), not_lt.1 hge⟩
      have hle := hξeq ▸ le_csSup ((nuSet_bddAbove rows α).mono hSsub) hmem
      exact (lt_add_one ξ).not_ge
        ((nuVal_le_nuVal_iff hR h1α hα hInd (Order.add_one_le_of_lt hξlt) hξ).1 hle)
    · exact ⟨hξeq.symm ▸ hsup_le, hx.2⟩
  · rintro ⟨ξ, hξ, hx⟩
    have hν := nuVal_mem_nuSet hR h1α hα hInd hξ
    unfold blockJBar at hx
    split_ifs at hx with hξlt
    · exact ⟨hν.1.1.trans hx.1,
        hx.2.le.trans (nuVal_mem_nuSet hR h1α hα hInd (Order.add_one_le_of_lt hξlt)).1.2⟩
    · exact ⟨hν.1.1.trans hx.1, hx.2⟩

/-- **Lemma 8.6 (Part 12, global):**
For every `ξ ≤ μ_α`, `[0, lh₂(ν_{α,ξ})] ≰₂ (lh₂(ν_{α,ξ}), ∞)`. -/
theorem noRow2Across_lh2_global (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ ≤ muVal rows α) :
    ∀ u ≤ lh2 rows (nuVal rows α ξ), ∀ y, lh2 rows (nuVal rows α ξ) < y → ¬ rows 2 u y := by
  set κ := kappaVal rows α
  set M := lh2 rows (nuVal rows α ξ)
  obtain ⟨hνM, hMlh, hMdvd⟩ := nuVal_le_lh2_le_lhVal hR h1α hα hInd hξ
  intro u huM y hMy h2
  have hr1_uM : rows 1 u M := (laws hR).between (rows2_rows1 hR h2) huM hMy.le
  have hudvd : κ ∣ u := dvd_of_rowOne_dvd hR h1α hα hInd hMdvd hr1_uM
  let ν' := rootK rows 2 u
  have hν'u : rows 2 ν' u := rootK_mem hR (by decide) (by decide) u
  have hν'y : rows 2 ν' y := by
    have h1 := (hR.2 2 (by decide) (by decide) ν' u).1 hν'u
    have h2' := (hR.2 2 (by decide) (by decide) u y).1 h2
    exact (hR.2 2 (by decide) (by decide) ν' y).2
      ⟨h1.1.trans h2'.1, fun b hl n p hs v hv =>
        (h1.2 b hl n p hs v hv).trans (h2'.2 b hl n p hs v fun i hi => (hv i hi).trans_le h1.1)⟩
  have hν'min : MinK rows 2 ν' := rootK_minK hR (by decide) (by decide) u
  have hν'leu : ν' ≤ u := rootK_le_self hR (by decide) (by decide) u
  have hκ_le_ν' : κ ≤ ν' := by
    by_contra hlt
    have h1 : rows 1 ν' κ :=
      (laws hR).between (rows2_rows1 hR hν'y) (not_le.1 hlt).le
        ((nuVal_mem_nuSet hR h1α hα hInd hξ).1.1.trans (hνM.trans hMy.le))
    exact (kappaVal_spec hR hα).1 ν' (not_le.1 hlt) h1
  have hν'dvd : κ ∣ ν' := dvd_of_rowOne_dvd hR h1α hα hInd hudvd (rows2_rows1 hR hν'u)
  have hν'mem : ν' ∈ NuSet rows α :=
    ⟨⟨hκ_le_ν', hν'leu.trans (huM.trans hMlh)⟩, hν'dvd, hν'min⟩
  obtain ⟨η, hη, hηeq⟩ := nuVal_surj hR h1α hα hInd hν'mem
  have hηleξ : η ≤ ξ := by
    by_contra hgt
    have hξlt : ξ < η := lt_of_not_ge hgt
    have hξ1 : ξ + 1 ≤ η := Order.add_one_le_of_lt hξlt
    have hltM := lh2_lt_nuVal_succ hR h1α hα hInd (hξlt.trans_le hη)
    have hle_ν' : nuVal rows α (ξ + 1) ≤ ν' :=
      hηeq ▸ (nuVal_le_nuVal_iff hR h1α hα hInd (hξ1.trans hη) hη).2 hξ1
    exact (hltM.trans_le hle_ν').not_ge (hν'leu.trans huM)
  have hlh2_η : lh2 rows (nuVal rows α η) ≤ M := by
    rcases eq_or_lt_of_le hηleξ with rfl | hηlt
    · exact le_rfl
    · exact ((lh2_lt_nuVal_succ hR h1α hα hInd (hηlt.trans_le hξ)).le.trans
        ((nuVal_le_nuVal_iff hR h1α hα hInd (Order.add_one_le_of_lt hηlt |>.trans hξ) hξ).2
          (Order.add_one_le_of_lt hηlt))).trans hνM
  have hy_le : y ≤ lh2 rows (nuVal rows α η) :=
    (isLhK_two_lh2_of_mem_compI hR hα (nuVal_mem_nuSet hR h1α hα hInd hη).1).2 y
      (hηeq.symm ▸ hν'y)
  exact hMy.not_ge (hy_le.trans hlh2_η)

end Def85AndLemma86

/-! ### 5. Carlson Lemma 8.7: Global Shift Isomorphism at `lh₂(ν_{α,ξ})` -/

section Lemma87

variable {rows : Rows}

/-- **Carlson Lemma 8.7 (Global shift isomorphism):**
For every `ξ ≤ μ_α`, `γ ↦ lh₂(ν_{α,ξ}) + γ` is a `{≤, rows 1, rows 2}`-isomorphism
from `[1, ∞)` onto `[lh₂(ν_{α,ξ}) + 1, ∞)`. -/
theorem row2_shift_iso (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ ≤ muVal rows α) :
    ∀ a b : O, 0 < a → a ≤ b →
      (rows 1 (lh2 rows (nuVal rows α ξ) + a) (lh2 rows (nuVal rows α ξ) + b) ↔ rows 1 a b) ∧
      (rows 2 (lh2 rows (nuVal rows α ξ) + a) (lh2 rows (nuVal rows α ξ) + b) ↔ rows 2 a b) := by
  intro a b ha hab
  have hNR : NoRow2Across rows (lh2 rows (nuVal rows α ξ)) b :=
    fun u hu y hy _ => noRow2Across_lh2_global hR h1α hα hInd hξ u hu y hy
  exact mainStructuralLemma hR b hNR a b ha hab le_rfl

/-- For `ξ < μ_α`, `lh₂(ν_{α,ξ}) + lh(κ_α) = lh(κ_α)`. -/
theorem lh2_add_lhVal_eq_lhVal (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ < muVal rows α) :
    lh2 rows (nuVal rows α ξ) + lhVal α = lhVal α := by
  set κ := kappaVal rows α
  set M := lh2 rows (nuVal rows α ξ)
  have hκ0 : 0 < κ := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hκlh : κ ≤ lhVal α := kappaVal_le_lhVal hR hα
  have hr1 : rows 1 (M + κ) (M + lhVal α) :=
    (row2_shift_iso hR h1α hα hInd hξ.le κ (lhVal α) hκ0 hκlh).1.2 (kappaVal_spec hR hα).2.1.1
  rw [← nuVal_succ_eq_lh2_add_kappa hR h1α hα hInd hξ] at hr1
  have hν1 := nuVal_mem_nuSet hR h1α hα hInd (Order.add_one_le_of_lt hξ)
  have hle := (isLh_rowOne_eq_lhVal_of_dvd_min2 hR h1α hα hInd hν1.1 hν1.2.1 hν1.2.2).2 hr1
  exact le_antisymm hle le_add_self

/-- For `ξ < μ_α` and `γ ∈ CompI rows α`, `lh₂(ν_{α,ξ}) + γ ∈ NuSet rows α ↔ γ ∈ NuSet rows α`. -/
private theorem lh2_add_mem_nuSet_iff (hR : presents (· ≤ 2) false rows) {α ξ γ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ < muVal rows α) (hγ : γ ∈ CompI rows α) :
    lh2 rows (nuVal rows α ξ) + γ ∈ NuSet rows α ↔ γ ∈ NuSet rows α := by
  set κ := kappaVal rows α
  set M := lh2 rows (nuVal rows α ξ)
  have hκ0 : 0 < κ := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hγ0 : 0 < γ := hκ0.trans_le hγ.1
  have hMdvd : κ ∣ M := (nuVal_le_lh2_le_lhVal hR h1α hα hInd hξ.le).2.2
  have hMγI : M + γ ∈ CompI rows α := by
    refine ⟨(nuVal_mem_nuSet hR h1α hα hInd hξ.le).1.1.trans
      ((nuVal_le_lh2_le_lhVal hR h1α hα hInd hξ.le).1.trans le_self_add), ?_⟩
    calc M + γ ≤ M + lhVal α := (add_le_add_iff_left M).2 hγ.2
      _ = lhVal α := lh2_add_lhVal_eq_lhVal hR h1α hα hInd hξ
  have hdvd_iff : κ ∣ M + γ ↔ κ ∣ γ := by
    rcases hMdvd with ⟨q, hq⟩
    constructor
    · rintro ⟨q', hq'⟩
      have hqle : q ≤ q' := by
        by_contra hgt
        have hlt : κ * q' < κ * q := mul_lt_mul_of_pos_left (lt_of_not_ge hgt) hκ0
        exact hlt.not_ge (by rw [← hq, ← hq']; exact le_self_add)
      refine ⟨q' - q, ?_⟩
      have : κ * q + κ * (q' - q) = κ * q + γ := by
        rw [← mul_add, Ordinal.add_sub_cancel_of_le hqle, ← hq, hq']
      exact ((add_right_inj (κ * q)).1 this).symm
    · rintro ⟨q', hq'⟩
      exact ⟨q + q', by rw [mul_add, ← hq, ← hq']⟩
  have hmin_iff : MinK rows 2 (M + γ) ↔ MinK rows 2 γ := by
    constructor
    · intro hmin β hβ h2
      rcases eq_zero_or_pos β with rfl | hβ0
      · exact (kappaVal_spec hR hα).1 0 hκ0
          ((laws hR).between (rows2_rows1 hR h2) zero_le hγ.1)
      · have h2' := (row2_shift_iso hR h1α hα hInd hξ.le β γ hβ0 hβ.le).2.2 h2
        exact hmin (M + β) ((add_lt_add_iff_left M).2 hβ) h2'
    · intro hmin u hu h2
      rcases le_or_gt u M with huM | hMu
      · exact noRow2Across_lh2_global hR h1α hα hInd hξ.le u huM (M + γ)
          (lt_add_of_pos_right M hγ0) h2
      · set β := u - M
        have hMβ : M + β = u := Ordinal.add_sub_cancel_of_le hMu.le
        have hβ0 : 0 < β := by
          by_contra h0
          have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
          rw [h0', add_zero] at hMβ
          exact hMu.ne hMβ
        have hβγ : β < γ := sub_lt_of_lt_add' hMu.le hu
        have h2' := (row2_shift_iso hR h1α hα hInd hξ.le β γ hβ0 hβγ.le).2.1 (hMβ.symm ▸ h2)
        exact hmin β hβγ h2'
  have hdvd_iff' : kappaVal rows α ∣ M + γ ↔ kappaVal rows α ∣ γ := hdvd_iff
  simp only [NuSet, Set.mem_setOf_eq, hMγI, hγ, true_and, hdvd_iff', hmin_iff]

/-- **Carlson Lemma 8.7 (Parts 2–3):**
For `ξ < μ_α`:
1. `(ξ + 1) + μ_α = μ_α`,
2. For all `η ≤ μ_α`, `ξ + 1 + η ≤ μ_α` and `ν_{α, ξ + 1 + η} = lh₂(ν_{α,ξ}) + ν_{α,η}`. -/
theorem nuVal_add_succ_and_muVal (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ < muVal rows α) :
    (ξ + 1) + muVal rows α = muVal rows α ∧
    ∀ η ≤ muVal rows α,
      (ξ + 1) + η ≤ muVal rows α ∧
      nuVal rows α ((ξ + 1) + η) = lh2 rows (nuVal rows α ξ) + nuVal rows α η := by
  set M := lh2 rows (nuVal rows α ξ)
  -- First prove by well-founded induction on `η` that `η ≤ muVal → ξ + 1 + η ≤ muVal ∧ nuVal (ξ + 1 + η) = M + nuVal η`.
  have hmain : ∀ η : O, η ≤ muVal rows α →
      (ξ + 1) + η ≤ muVal rows α ∧
      nuVal rows α ((ξ + 1) + η) = M + nuVal rows α η := by
    intro η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      intro hη
      have hνη := nuVal_mem_nuSet hR h1α hα hInd hη
      have hMνη : M + nuVal rows α η ∈ NuSet rows α :=
        (lh2_add_mem_nuSet_iff hR h1α hα hInd hξ hνη.1).2 hνη
      obtain ⟨ζ, hζ, hζeq⟩ := nuVal_surj hR h1α hα hInd hMνη
      suffices hζ_eq : ζ = (ξ + 1) + η by
        rw [← hζ_eq]
        exact ⟨hζ, hζeq⟩
      -- Show `(ξ + 1) + η ≤ ζ` and `ζ ≤ (ξ + 1) + η`.
      have hle1 : (ξ + 1) + η ≤ ζ := by
        rcases eq_zero_or_pos η with rfl | hη0
        · rw [add_zero]
          have h0 : nuVal rows α (ξ + 1) = nuVal rows α ζ := by
            rw [hζeq, nuVal_zero hR h1α hα hInd, nuVal_succ_eq_lh2_add_kappa hR h1α hα hInd hξ]
          exact ((nuVal_le_nuVal_iff hR h1α hα hInd (Order.add_one_le_of_lt hξ) hζ).1 h0.le)
        · by_contra hgt
          have hζ_lt : ζ < (ξ + 1) + η := lt_of_not_ge hgt
          -- Either `ζ < ξ + 1` (impossible since `nuVal (ξ + 1) = M + κ ≤ M + nuVal η = nuVal ζ`)
          -- or `ζ = (ξ + 1) + η'` with `η' < η` (contradicts IH).
          rcases lt_or_ge ζ (ξ + 1) with hlt | hge
          · have h1 : nuVal rows α ζ < nuVal rows α (ξ + 1) :=
              (nuVal_lt_nuVal_iff hR h1α hα hInd hζ (Order.add_one_le_of_lt hξ)).2 hlt
            rw [hζeq, nuVal_succ_eq_lh2_add_kappa hR h1α hα hInd hξ] at h1
            exact h1.not_ge ((add_le_add_iff_left M).2 hνη.1.1)
          · set η' := ζ - (ξ + 1)
            have hη'eq : (ξ + 1) + η' = ζ := Ordinal.add_sub_cancel_of_le hge
            have hη'lt : η' < η := sub_lt_of_lt_add' hge hζ_lt
            have h1 := (ih η' hη'lt (hη'lt.le.trans hη)).2
            rw [hη'eq, hζeq] at h1
            have h2 : nuVal rows α η = nuVal rows α η' := (add_right_inj M).1 h1
            exact ((nuVal_lt_nuVal_iff hR h1α hα hInd (hη'lt.le.trans hη) hη).2 hη'lt).ne h2.symm
      have hle2 : ζ ≤ (ξ + 1) + η := by
        by_contra hgt
        have hlt : (ξ + 1) + η < ζ := lt_of_not_ge hgt
        have hζ_ge : ξ + 1 ≤ ζ := le_self_add.trans hlt.le
        have hνζ := nuVal_mem_nuSet hR h1α hα hInd hζ
        -- Wait: `nuVal ((ξ + 1) + η) < nuVal ζ = M + nuVal η`, so `nuVal ((ξ + 1) + η) = M + γ` for some `γ < nuVal η`.
        have h1_le : (ξ + 1) + η ≤ muVal rows α := hlt.le.trans hζ
        have hν_next := nuVal_mem_nuSet hR h1α hα hInd h1_le
        have hMκ_le : M + kappaVal rows α ≤ nuVal rows α ((ξ + 1) + η) := by
          rw [← nuVal_succ_eq_lh2_add_kappa hR h1α hα hInd hξ]
          exact (nuVal_le_nuVal_iff hR h1α hα hInd (Order.add_one_le_of_lt hξ) h1_le).2 le_self_add
        have hM_le : M ≤ nuVal rows α ((ξ + 1) + η) := le_self_add.trans hMκ_le
        set γ := nuVal rows α ((ξ + 1) + η) - M
        have hMγ : M + γ = nuVal rows α ((ξ + 1) + η) := Ordinal.add_sub_cancel_of_le hM_le
        have hκ_le_γ : kappaVal rows α ≤ γ := (add_le_add_iff_left M).1 (hMγ.symm ▸ hMκ_le)
        have hγ_lt : γ < nuVal rows α η := by
          apply (add_lt_add_iff_left M).1
          rw [hMγ, ← hζeq]
          exact (nuVal_lt_nuVal_iff hR h1α hα hInd h1_le hζ).2 hlt
        have hγI : γ ∈ CompI rows α := ⟨hκ_le_γ, hγ_lt.le.trans hνη.1.2⟩
        have hγmem : γ ∈ NuSet rows α :=
          (lh2_add_mem_nuSet_iff hR h1α hα hInd hξ hγI).1 (hMγ.symm ▸ hν_next)
        obtain ⟨η', hη', hη'eq⟩ := nuVal_surj hR h1α hα hInd hγmem
        have hη'lt : η' < η :=
          (nuVal_lt_nuVal_iff hR h1α hα hInd hη' hη).1 (hη'eq.symm ▸ hγ_lt)
        have hIH := (ih η' hη'lt hη').2
        rw [hη'eq, hMγ] at hIH
        have hlt_eq : nuVal rows α ((ξ + 1) + η') < nuVal rows α ((ξ + 1) + η) :=
          (nuVal_lt_nuVal_iff hR h1α hα hInd (ih η' hη'lt hη').1 h1_le).2
            ((add_lt_add_iff_left (ξ + 1)).2 hη'lt)
        exact hlt_eq.ne hIH
      exact le_antisymm hle2 hle1
  refine ⟨le_antisymm (hmain (muVal rows α) le_rfl).1 le_add_self, hmain⟩

theorem nuVal_add_succ (hR : presents (· ≤ 2) false rows) {α ξ η : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ < muVal rows α) (hη : η ≤ muVal rows α) :
    nuVal rows α ((ξ + 1) + η) = lh2 rows (nuVal rows α ξ) + nuVal rows α η :=
  ((nuVal_add_succ_and_muVal hR h1α hα hInd hξ).2 η hη).2

/-- **Carlson Lemma 8.7 (Part 4):**
For `ξ < μ_α` and `η ≤ μ_α`, `lh₂(ν_{α, ξ + 1 + η}) = lh₂(ν_{α,ξ}) + lh₂(ν_{α,η})`. -/
theorem lh2_nuVal_add_succ (hR : presents (· ≤ 2) false rows) {α ξ η : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ < muVal rows α) (hη : η ≤ muVal rows α) :
    lh2 rows (nuVal rows α ((ξ + 1) + η)) =
      lh2 rows (nuVal rows α ξ) + lh2 rows (nuVal rows α η) := by
  set M := lh2 rows (nuVal rows α ξ)
  have hle_mu := ((nuVal_add_succ_and_muVal hR h1α hα hInd hξ).2 η hη).1
  have hν_eq := nuVal_add_succ hR h1α hα hInd hξ hη
  have hνη := nuVal_mem_nuSet hR h1α hα hInd hη
  have hν_sum := nuVal_mem_nuSet hR h1α hα hInd hle_mu
  have hκ0 : 0 < kappaVal rows α := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hνη0 : 0 < nuVal rows α η := hκ0.trans_le hνη.1.1
  have hlh2_η := isLhK_two_lh2_of_mem_compI hR hα hνη.1
  have hlh2_sum := isLhK_two_lh2_of_mem_compI hR hα hν_sum.1
  have h1 : rows 2 (M + nuVal rows α η) (M + lh2 rows (nuVal rows α η)) :=
    (row2_shift_iso hR h1α hα hInd hξ.le _ _ hνη0 (rows_le hR (by decide) hlh2_η.1)).2.2 hlh2_η.1
  have hle1 : M + lh2 rows (nuVal rows α η) ≤ lh2 rows (nuVal rows α ((ξ + 1) + η)) :=
    hlh2_sum.2 _ (hν_eq.symm ▸ h1)
  have hle2 : lh2 rows (nuVal rows α ((ξ + 1) + η)) ≤ M + lh2 rows (nuVal rows α η) := by
    have hM_le : M ≤ lh2 rows (nuVal rows α ((ξ + 1) + η)) := by
      calc M ≤ M + nuVal rows α η := le_self_add
        _ = nuVal rows α ((ξ + 1) + η) := hν_eq.symm
        _ ≤ lh2 rows (nuVal rows α ((ξ + 1) + η)) := rows_le hR (by decide) hlh2_sum.1
    set d := lh2 rows (nuVal rows α ((ξ + 1) + η)) - M
    have hMd : M + d = lh2 rows (nuVal rows α ((ξ + 1) + η)) := Ordinal.add_sub_cancel_of_le hM_le
    have hνη_le_d : nuVal rows α η ≤ d := by
      apply (add_le_add_iff_left M).1
      rw [hMd, ← hν_eq]
      exact rows_le hR (by decide) hlh2_sum.1
    have h2 : rows 2 (nuVal rows α η) d :=
      (row2_shift_iso hR h1α hα hInd hξ.le _ _ hνη0 hνη_le_d).2.1
        (by rw [← hν_eq, hMd]; exact hlh2_sum.1)
    rw [← hMd]
    exact (add_le_add_iff_left M).2 (hlh2_η.2 d h2)
  exact le_antisymm hle2 hle1

end Lemma87

/-! ### 6. Carlson Theorem 8.8: `μ_α` Is Infinite Additively Indecomposable -/

section Theorem88

variable {rows : Rows}

private theorem epsilon_implies_inf_addIndecomp {α : O} (heps : (ω : O) ^ α = α) :
    1 < α ∧ AddIndecomp α := by
  have hInd : AddIndecomp α := heps ▸ addIndecomp_opow_omega α
  have h1α : 1 < α := by
    by_contra hle
    have hle1 : α ≤ 1 := not_lt.1 hle
    rcases eq_zero_or_pos α with rfl | hα0
    · rw [Ordinal.opow_zero] at heps
      exact zero_ne_one heps.symm
    · have hα1 : α = 1 := le_antisymm hle1 (Order.one_le_iff_pos.2 hα0)
      rw [hα1, Ordinal.opow_one] at heps
      exact Ordinal.one_lt_omega0.ne heps.symm
  exact ⟨h1α, hInd⟩

/-- **Carlson (2016) Part I, Theorem 8.8 (`ρ = 1`):**
For every epsilon number `α < canonicalAnswer 2`:
1. `theta2 rows α = muVal rows α + 1`,
2. `0 < muVal rows α` and `ω ≤ muVal rows α`,
3. `AddIndecomp (muVal rows α)` (equivalently `∃ γ > 0, muVal rows α = ω ^ γ`). -/
theorem muVal_pos_of_epsilon (hR : presents (· ≤ 2) false rows) {α : O}
    (hα : α < canonicalAnswer 2) (heps : (ω : O) ^ α = α) :
    0 < muVal rows α := by
  obtain ⟨h1α, hInd⟩ := epsilon_implies_inf_addIndecomp heps
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have h2le : κ + κ ≤ lhVal α := by
    have hω := (kappaVal_mul_omega_le_lhVal_of_epsilon hR hα heps).1
    calc κ + κ = κ * ((2 : ℕ) : O) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one, mul_add_one, mul_one]
      _ ≤ κ * ω := mul_le_mul_right (Ordinal.natCast_lt_omega0 2).le κ
      _ ≤ lhVal α := hω
  have hmem : κ + κ ∈ NuSet rows α := by
    have h0 := lh2_add_kappa_mem_nuSet hR h1α hα hInd zero_le
      (by rwa [lh2_nuVal_zero hR h1α hα hInd])
    rwa [lh2_nuVal_zero hR h1α hα hInd] at h0
  obtain ⟨ξ, hξ, hξeq⟩ := nuVal_surj hR h1α hα hInd hmem
  have h0ξ : 0 < ξ := by
    refine (nuVal_lt_nuVal_iff hR h1α hα hInd zero_le hξ).1 ?_
    rw [nuVal_zero hR h1α hα hInd, hξeq]
    exact lt_add_of_pos_right κ hκ0
  exact h0ξ.trans_le hξ

theorem muVal_addIndecomp (hR : presents (· ≤ 2) false rows) {α : O}
    (hα : α < canonicalAnswer 2) (heps : (ω : O) ^ α = α) :
    AddIndecomp (muVal rows α) := by
  obtain ⟨h1α, hInd⟩ := epsilon_implies_inf_addIndecomp heps
  refine ⟨muVal_pos_of_epsilon hR hα heps, fun γ hγ => ?_⟩
  have hsum := (nuVal_add_succ_and_muVal hR h1α hα hInd hγ).1
  exact le_antisymm ((add_le_add_left le_self_add (muVal rows α)).trans_eq hsum) le_add_self

theorem omega0_le_muVal (hR : presents (· ≤ 2) false rows) {α : O}
    (hα : α < canonicalAnswer 2) (heps : (ω : O) ^ α = α) :
    (ω : O) ≤ muVal rows α := by
  obtain ⟨h1α, hInd⟩ := epsilon_implies_inf_addIndecomp heps
  have hpos := muVal_pos_of_epsilon hR hα heps
  have h1 : 1 + muVal rows α = muVal rows α := by
    have h := (nuVal_add_succ_and_muVal hR h1α hα hInd hpos).1
    rwa [zero_add] at h
  rw [Ordinal.omega0_le]
  intro n
  induction n with
  | zero => exact zero_le
  | succ n ih =>
    have hlt : (n : O) < muVal rows α := by
      rcases eq_or_lt_of_le ih with heq | hlt
      · exfalso
        have hsucc : 1 + (n : O) = (n : O) := by rw [heq]; exact h1
        have h2 : ((1 + n : ℕ) : O) = (n : O) := by simpa using hsucc
        have : 1 + n = n := Nat.cast_injective h2
        omega
      · exact hlt
    exact Order.add_one_le_of_lt hlt

theorem muVal_exists_opow (hR : presents (· ≤ 2) false rows) {α : O}
    (hα : α < canonicalAnswer 2) (heps : (ω : O) ^ α = α) :
    ∃ γ : O, 0 < γ ∧ muVal rows α = (ω : O) ^ γ := by
  obtain ⟨γ, hγ⟩ := addIndecomp_iff_exists_opow.1 (muVal_addIndecomp hR hα heps)
  have hγ0 : 0 < γ := by
    by_contra h0
    have h0' : γ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    rw [h0', Ordinal.opow_zero] at hγ
    exact (Ordinal.one_lt_omega0.trans_le (omega0_le_muVal hR hα heps)).ne hγ.symm
  exact ⟨γ, hγ0, hγ⟩

end Theorem88

/-! ### 7. Carlson Theorem 8.9: First Recurrence Theorem for `≤₂` -/

section Theorem89

variable {rows : Rows}

/-- A `{≤, rows 1, rows 2}`-isomorphism between two subsets `A, B ⊆ Ord`. -/
def BlockIso (rows : Rows) (A B : Set O) : Prop :=
  ∃ f : O → O,
    (∀ x ∈ A, f x ∈ B) ∧
    (∀ y ∈ B, ∃ x ∈ A, f x = y) ∧
    (∀ x ∈ A, ∀ y ∈ A,
      (f x ≤ f y ↔ x ≤ y) ∧
      (rows 1 (f x) (f y) ↔ rows 1 x y) ∧
      (rows 2 (f x) (f y) ↔ rows 2 x y))

theorem BlockIso.refl (A : Set O) : BlockIso rows A A :=
  ⟨id, fun _ h => h, fun y hy => ⟨y, hy, rfl⟩, fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩

theorem BlockIso.symm {A B : Set O} (h : BlockIso rows A B) : BlockIso rows B A := by
  obtain ⟨f, hmap, hsurj, hiso⟩ := h
  let g : O → O := fun y => if hy : y ∈ B then Classical.choose (hsurj y hy) else 0
  have hg_mem : ∀ y ∈ B, g y ∈ A := fun y hy => by
    simp only [g, dif_pos hy]; exact (Classical.choose_spec (hsurj y hy)).1
  have hg_eq : ∀ y ∈ B, f (g y) = y := fun y hy => by
    simp only [g, dif_pos hy]; exact (Classical.choose_spec (hsurj y hy)).2
  have hf_inj : ∀ x₁ ∈ A, ∀ x₂ ∈ A, f x₁ = f x₂ → x₁ = x₂ := fun x₁ h1 x₂ h2 heq =>
    le_antisymm ((hiso x₁ h1 x₂ h2).1.1 heq.le) ((hiso x₂ h2 x₁ h1).1.1 heq.symm.le)
  refine ⟨g, hg_mem, fun x hx => ⟨f x, hmap x hx, hf_inj _ (hg_mem _ (hmap x hx)) _ hx (hg_eq _ (hmap x hx))⟩,
    fun y₁ h1 y₂ h2 => ?_⟩
  have h0 := hiso (g y₁) (hg_mem y₁ h1) (g y₂) (hg_mem y₂ h2)
  rw [hg_eq y₁ h1, hg_eq y₂ h2] at h0
  exact ⟨h0.1.symm, h0.2.1.symm, h0.2.2.symm⟩

theorem BlockIso.trans {A B C : Set O} (h₁ : BlockIso rows A B) (h₂ : BlockIso rows B C) :
    BlockIso rows A C := by
  obtain ⟨f, hfm, hfs, hfi⟩ := h₁
  obtain ⟨g, hgm, hgs, hgi⟩ := h₂
  refine ⟨g ∘ f, fun x hx => hgm _ (hfm x hx), fun z hz => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hgs z hz
    obtain ⟨x, hx, rfl⟩ := hfs y hy
    exact ⟨x, hx, rfl⟩
  · have h1 := hfi x hx y hy
    have h2 := hgi (f x) (hfm x hx) (f y) (hfm y hy)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Shift isomorphism `blockJ ζ ≅ blockJ (ξ + 1 + ζ)` via `γ ↦ lh₂(ν_{α,ξ}) + γ`. -/
theorem blockJ_shift_iso (hR : presents (· ≤ 2) false rows) {α ξ ζ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ < muVal rows α) (hζ : ζ ≤ muVal rows α) :
    BlockIso rows (blockJ rows α ζ) (blockJ rows α ((ξ + 1) + ζ)) := by
  set M := lh2 rows (nuVal rows α ξ)
  have hκ0 : 0 < kappaVal rows α := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hνζ := nuVal_mem_nuSet hR h1α hα hInd hζ
  have hnu_eq := nuVal_add_succ hR h1α hα hInd hξ hζ
  have hlh_eq := lh2_nuVal_add_succ hR h1α hα hInd hξ hζ
  refine ⟨fun γ => M + γ, ?_, ?_, ?_⟩
  · intro x hx
    simp only [blockJ, Set.mem_Icc] at hx ⊢
    rw [hlh_eq, hnu_eq]
    exact ⟨(add_le_add_iff_left M).2 hx.1, (add_le_add_iff_left M).2 hx.2⟩
  · intro y hy
    simp only [blockJ, Set.mem_Icc] at hy
    rw [hlh_eq, hnu_eq] at hy
    have hMle : M ≤ y := le_self_add.trans hy.1
    refine ⟨y - M, ⟨?_, ?_⟩, Ordinal.add_sub_cancel_of_le hMle⟩
    · exact (add_le_add_iff_left M).1 (by rw [Ordinal.add_sub_cancel_of_le hMle]; exact hy.1)
    · exact (add_le_add_iff_left M).1 (by rw [Ordinal.add_sub_cancel_of_le hMle]; exact hy.2)
  · intro x hx y hy
    have hx0 : 0 < x := hκ0.trans_le (hνζ.1.1.trans hx.1)
    have hy0 : 0 < y := hκ0.trans_le (hνζ.1.1.trans hy.1)
    refine ⟨add_le_add_iff_left M, ?_, ?_⟩
    · by_cases hxy : x ≤ y
      · exact (row2_shift_iso hR h1α hα hInd hξ.le x y hx0 hxy).1
      · exact iff_of_false
          (fun h => hxy ((add_le_add_iff_left M).1 (rows_le hR (by decide) h)))
          (fun h => hxy (rows_le hR (by decide) h))
    · by_cases hxy : x ≤ y
      · exact (row2_shift_iso hR h1α hα hInd hξ.le x y hx0 hxy).2
      · exact iff_of_false
          (fun h => hxy ((add_le_add_iff_left M).1 (rows_le hR (by decide) h)))
          (fun h => hxy (rows_le hR (by decide) h))

/-- Shift isomorphism `blockJBar ζ ≅ blockJBar (ξ + 1 + ζ)` via `γ ↦ lh₂(ν_{α,ξ}) + γ`. -/
theorem blockJBar_shift_iso (hR : presents (· ≤ 2) false rows) {α ξ ζ : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (hξ : ξ < muVal rows α) (hζ : ζ ≤ muVal rows α) :
    BlockIso rows (blockJBar rows α ζ) (blockJBar rows α ((ξ + 1) + ζ)) := by
  set M := lh2 rows (nuVal rows α ξ)
  have hκ0 : 0 < kappaVal rows α := kappa_pos_of_inf_addIndecomp hR h1α hα hInd
  have hνζ := nuVal_mem_nuSet hR h1α hα hInd hζ
  have hmu_eq := (nuVal_add_succ_and_muVal hR h1α hα hInd hξ).1
  have hnu_eq := nuVal_add_succ hR h1α hα hInd hξ hζ
  have hlt_iff : (ξ + 1) + ζ < muVal rows α ↔ ζ < muVal rows α := by
    conv_lhs => rw [← hmu_eq]
    exact add_lt_add_iff_left (ξ + 1)
  refine ⟨fun γ => M + γ, ?_, ?_, ?_⟩
  · intro x hx
    unfold blockJBar at hx ⊢
    split_ifs at hx ⊢ with h1 h2 h2
    · rw [hnu_eq, add_assoc, nuVal_add_succ hR h1α hα hInd hξ (Order.add_one_le_of_lt h2)]
      exact ⟨(add_le_add_iff_left M).2 hx.1, (add_lt_add_iff_left M).2 hx.2⟩
    · exact absurd (hlt_iff.1 h1) h2
    · exact absurd (hlt_iff.2 h2) h1
    · rw [hnu_eq, ← lh2_add_lhVal_eq_lhVal hR h1α hα hInd hξ]
      exact ⟨(add_le_add_iff_left M).2 hx.1, (add_le_add_iff_left M).2 hx.2⟩
  · intro y hy
    unfold blockJBar at hy ⊢
    split_ifs at hy ⊢ with h1 h2 h2
    · rw [hnu_eq, add_assoc, nuVal_add_succ hR h1α hα hInd hξ (Order.add_one_le_of_lt h1)] at hy
      have hMle : M ≤ y := le_self_add.trans hy.1
      refine ⟨y - M, ⟨?_, ?_⟩, Ordinal.add_sub_cancel_of_le hMle⟩
      · exact (add_le_add_iff_left M).1 (by rw [Ordinal.add_sub_cancel_of_le hMle]; exact hy.1)
      · exact (add_lt_add_iff_left M).1 (by rw [Ordinal.add_sub_cancel_of_le hMle]; exact hy.2)
    · exact absurd (hlt_iff.2 h1) h2
    · exact absurd (hlt_iff.1 h2) h1
    · rw [hnu_eq, ← lh2_add_lhVal_eq_lhVal hR h1α hα hInd hξ] at hy
      have hMle : M ≤ y := le_self_add.trans hy.1
      refine ⟨y - M, ⟨?_, ?_⟩, Ordinal.add_sub_cancel_of_le hMle⟩
      · exact (add_le_add_iff_left M).1 (by rw [Ordinal.add_sub_cancel_of_le hMle]; exact hy.1)
      · exact (add_le_add_iff_left M).1 (by rw [Ordinal.add_sub_cancel_of_le hMle]; exact hy.2)
  · intro x hx y hy
    have hx_ge : nuVal rows α ζ ≤ x := by
      unfold blockJBar at hx; split_ifs at hx <;> exact hx.1
    have hy_ge : nuVal rows α ζ ≤ y := by
      unfold blockJBar at hy; split_ifs at hy <;> exact hy.1
    have hx0 : 0 < x := hκ0.trans_le (hνζ.1.1.trans hx_ge)
    refine ⟨add_le_add_iff_left M, ?_, ?_⟩
    · by_cases hxy : x ≤ y
      · exact (row2_shift_iso hR h1α hα hInd hξ.le x y hx0 hxy).1
      · exact iff_of_false
          (fun h => hxy ((add_le_add_iff_left M).1 (rows_le hR (by decide) h)))
          (fun h => hxy (rows_le hR (by decide) h))
    · by_cases hxy : x ≤ y
      · exact (row2_shift_iso hR h1α hα hInd hξ.le x y hx0 hxy).2
      · exact iff_of_false
          (fun h => hxy ((add_le_add_iff_left M).1 (rows_le hR (by decide) h)))
          (fun h => hxy (rows_le hR (by decide) h))

/-- **Carlson (2016) Part I, Theorem 8.9 (First Recurrence Theorem for `≤₂`, Part A):**
`J̄_{α,0} ≅ J̄_{α,1}` (and `J_{α,0} ≅ J_{α,1}`). -/
theorem firstRecurrence_row2_zero_one (hR : presents (· ≤ 2) false rows) {α : O}
    (hα : α < canonicalAnswer 2) (heps : (ω : O) ^ α = α) :
    BlockIso rows (blockJBar rows α 0) (blockJBar rows α 1) ∧
    BlockIso rows (blockJ rows α 0) (blockJ rows α 1) := by
  obtain ⟨h1α, hInd⟩ := epsilon_implies_inf_addIndecomp heps
  have hpos := muVal_pos_of_epsilon hR hα heps
  refine ⟨?_, ?_⟩
  · simpa using blockJBar_shift_iso hR h1α hα hInd hpos zero_le
  · simpa using blockJ_shift_iso hR h1α hα hInd hpos zero_le

/-- **Carlson (2016) Part I, Theorem 8.9 (First Recurrence Theorem for `≤₂`, Part B):**
For every epsilon number `α < canonicalAnswer 2`, every `ξ < μ_α`, and every `0 < η ≤ μ_α`,
`J̄_{α, ξ + η} ≅ J̄_{α, η}` and `J_{α, ξ + η} ≅ J_{α, η}`. -/
theorem firstRecurrence_row2 (hR : presents (· ≤ 2) false rows) {α ξ η : O}
    (hα : α < canonicalAnswer 2) (heps : (ω : O) ^ α = α)
    (hξ : ξ < muVal rows α) (hη0 : 0 < η) (hη : η ≤ muVal rows α) :
    BlockIso rows (blockJBar rows α (ξ + η)) (blockJBar rows α η) ∧
    BlockIso rows (blockJ rows α (ξ + η)) (blockJ rows α η) := by
  obtain ⟨h1α, hInd⟩ := epsilon_implies_inf_addIndecomp heps
  have hpos := muVal_pos_of_epsilon hR hα heps
  have h1le : (1 : O) ≤ η := Order.one_le_iff_pos.2 hη0
  set ζ := η - 1
  have h1ζ : 1 + ζ = η := Ordinal.add_sub_cancel_of_le h1le
  have hζ_le : ζ ≤ muVal rows α := le_add_self.trans (h1ζ.symm ▸ hη)
  have hξζ : ξ + η = (ξ + 1) + ζ := by rw [← h1ζ, add_assoc]
  have h0ζ : η = (0 + 1) + ζ := by rw [zero_add, h1ζ]
  refine ⟨?_, ?_⟩
  · rw [hξζ, h0ζ]
    exact (blockJBar_shift_iso hR h1α hα hInd hξ hζ_le).symm.trans
      (blockJBar_shift_iso hR h1α hα hInd hpos hζ_le)
  · rw [hξζ, h0ζ]
    exact (blockJ_shift_iso hR h1α hα hInd hξ hζ_le).symm.trans
      (blockJ_shift_iso hR h1α hα hInd hpos hζ_le)

end Theorem89

/-! ### 8. Exact Calibration at `α = ε₀` and `R1Calculator` `< ε₀` Verification -/

section Eps0Calibration

open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnFirstPairWitness
open LogicUnity.CrossRepo.RnEpsilonLowerBound
open R1Calculator

variable {rows : Rows}

private theorem omega0_opow_eps0 (hR : presents (· ≤ 2) false rows) :
    (ω : O) ^ (ε₀ : O) = ε₀ := by
  have hε : (ε₀ : O) < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0 le_rfl
  have hε0 : (0 : O) < ε₀ := eps_pos
  exact (kappaVal_rowOne_double_iff_epsilon hR hε0 hε).1 (lhVal_eps0_epsilon_laws hR).2.1

private theorem min2_of_lt_eps0_mul_omega_succ (hR : presents (· ≤ 2) false rows) {x : O}
    (hx : x < ε₀ * (ω + 1)) :
    MinK rows 2 x := by
  intro β hβ h2
  rcases pair_cases hR hβ h2 with ⟨k, -, rfl⟩ | ⟨-, hy⟩
  · have hle : ε₀ * (ω + 1) ≤ Bw (k + 1) := by
      rw [Bw_succ_eq]
      refine mul_le_mul_right ?_ ε₀
      refine add_le_add_left ?_ 1
      calc (ω : O) = ω * 1 := (mul_one ω).symm
        _ ≤ ω * ((k : O) + 1) := mul_le_mul_right le_add_self ω
    exact hx.not_ge hle
  · have hlt : ε₀ * (ω + 1) < ε₀ * ω ^ 2 := by
      have hB1 : Bw 1 = ε₀ * (ω + 1) := by rw [Bw_succ_eq 0]; simp
      rw [← hB1]
      exact Bw_lt_top 1
    exact (hx.trans hlt).not_ge hy

/-- Exact characterization of `NuSet rows ε₀`: it consists of `ε₀ * (n + 1)` (`n : ℕ`)
together with its maximum `ε₀ * ω`. -/
theorem mem_nuSet_eps0_iff (hR : presents (· ≤ 2) false rows) (x : O) :
    x ∈ NuSet rows ε₀ ↔ (∃ n : ℕ, x = ε₀ * ((n : O) + 1)) ∨ x = ε₀ * ω := by
  have hκ : kappaVal rows ε₀ = ε₀ := kappaVal_eps0 hR
  have hlh : lhVal ε₀ = ε₀ * (ω + 1) := lhVal_eps0
  constructor
  · rintro ⟨⟨hlo, hhi⟩, ⟨q, rfl⟩, hmin⟩
    rw [hκ] at hlo hhi hmin ⊢
    rw [hlh] at hhi
    have hq_ge1 : 1 ≤ q := by
      by_contra hlt
      have hq0 : q = 0 := nonpos_iff_eq_zero.1 (by
        have : q < 1 := lt_of_not_ge hlt
        exact Order.le_of_lt_add_one (by simpa using this))
      rw [hq0, mul_zero] at hlo
      exact eps_pos.not_ge hlo
    have hq_le : q ≤ ω + 1 := by
      by_contra hgt
      have hlt : ε₀ * (ω + 1) < ε₀ * q := mul_lt_mul_of_pos_left (lt_of_not_ge hgt) eps_pos
      exact hlt.not_ge hhi
    have hq_ne_top : q ≠ ω + 1 := by
      intro hq
      subst hq
      exact (firstPair_min2_comp2_lh2 hR).2.1 hmin
    have hq_le_ω : q ≤ ω := Order.le_of_lt_add_one (lt_of_le_of_ne hq_le hq_ne_top)
    rcases eq_or_lt_of_le hq_le_ω with rfl | hq_lt
    · exact Or.inr rfl
    · obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hq_lt
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp at hq_ge1
      refine Or.inl ⟨m - 1, ?_⟩
      have hm_eq : (m : O) = ((m - 1 : ℕ) : O) + 1 := by
        have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
        conv_lhs => rw [this]
        simp
      rw [hm_eq]
  · rintro (⟨n, rfl⟩ | rfl)
    · have hnlt : (n : O) + 1 < ω + 1 := by
        have h1 : ((n + 1 : ℕ) : O) < ω := Ordinal.natCast_lt_omega0 (n + 1)
        have h2 : (n : O) + 1 < ω := by simpa [Nat.cast_add, Nat.cast_one] using h1
        exact h2.trans (lt_add_one ω)
      have hlt : ε₀ * ((n : O) + 1) < ε₀ * (ω + 1) := mul_lt_mul_of_pos_left hnlt eps_pos
      refine ⟨⟨?_, ?_⟩, ?_, min2_of_lt_eps0_mul_omega_succ hR hlt⟩
      · rw [hκ]; calc (ε₀ : O) = ε₀ * 1 := (mul_one ε₀).symm
          _ ≤ ε₀ * ((n : O) + 1) := mul_le_mul_right le_add_self ε₀
      · rw [hlh]; exact hlt.le
      · rw [hκ]; exact ⟨(n : O) + 1, rfl⟩
    · have hlt : ε₀ * ω < ε₀ * (ω + 1) := mul_lt_mul_of_pos_left (lt_add_one ω) eps_pos
      refine ⟨⟨?_, ?_⟩, ?_, (firstPair_min2_comp2_lh2 hR).1⟩
      · rw [hκ]; calc (ε₀ : O) = ε₀ * 1 := (mul_one ε₀).symm
          _ ≤ ε₀ * ω := mul_le_mul_right Ordinal.one_lt_omega0.le ε₀
      · rw [hlh]; exact hlt.le
      · rw [hκ]; exact ⟨ω, rfl⟩

/-- **Exact `ε₀` calibration (corroborating Wilken 2021 §3.1 `μ_{ε₀} = ω`):**
In pure `R₂`, `muVal rows ε₀ = ω`, `theta2 rows ε₀ = ω + 1`, `nuVal rows ε₀ n = ε₀ * (n + 1)`
for all `n : ℕ`, `nuVal rows ε₀ ω = ε₀ * ω`, and `lh2 rows (nuVal rows ε₀ ω) = ε₀ * (ω + 1)`. -/
theorem eps0_row2_calibration (hR : presents (· ≤ 2) false rows) :
    muVal rows ε₀ = ω ∧
    theta2 rows ε₀ = ω + 1 ∧
    (∀ n : ℕ, nuVal rows ε₀ (n : O) = ε₀ * ((n : O) + 1)) ∧
    nuVal rows ε₀ ω = ε₀ * ω ∧
    lh2 rows (nuVal rows ε₀ ω) = ε₀ * (ω + 1) := by
  have hε : (ε₀ : O) < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0 le_rfl
  have heps : (ω : O) ^ (ε₀ : O) = ε₀ := omega0_opow_eps0 hR
  obtain ⟨h1ε, hIndε⟩ := epsilon_implies_inf_addIndecomp heps
  have hsup : sSup (NuSet rows ε₀) = ε₀ * ω := by
    apply le_antisymm
    · refine csSup_le (nuSet_nonempty hR hε) ?_
      intro x hx
      rcases (mem_nuSet_eps0_iff hR x).1 hx with ⟨n, rfl⟩ | rfl
      · exact mul_le_mul_right
          (by
            have h1 : ((n + 1 : ℕ) : O) ≤ ω := (Ordinal.natCast_lt_omega0 (n + 1)).le
            simp only [Nat.cast_add, Nat.cast_one] at h1
            exact h1) ε₀
      · exact le_rfl
    · exact le_csSup (nuSet_bddAbove rows ε₀) ((mem_nuSet_eps0_iff hR (ε₀ * ω)).2 (Or.inr rfl))
  -- Build a `RelIso` from `ULift.{1} ℕ` to `{ν // ν ∈ NuSet rows ε₀ ∧ ν < sSup (NuSet rows ε₀)}`.
  let T : Set O := {ν : O | ν ∈ NuSet rows ε₀ ∧ ν < sSup (NuSet rows ε₀)}
  let e : (ULift.down ⁻¹'o ((· < ·) : ℕ → ℕ → Prop)) ≃r ((· < ·) : T → T → Prop) :=
    { toFun := fun n =>
        ⟨ε₀ * ((n.down : O) + 1),
          (mem_nuSet_eps0_iff hR _).2 (Or.inl ⟨n.down, rfl⟩),
          hsup.symm ▸ mul_lt_mul_of_pos_left
            (by simpa [Nat.cast_add, Nat.cast_one] using Ordinal.natCast_lt_omega0 (n.down + 1)) eps_pos⟩
      invFun := fun x =>
        if h : ∃ n : ℕ, x.1 = ε₀ * ((n : O) + 1) then ULift.up (Classical.choose h) else ULift.up 0
      left_inv := fun n => by
        dsimp only
        have hex : ∃ m : ℕ, ε₀ * ((n.down : O) + 1) = ε₀ * ((m : O) + 1) := ⟨n.down, rfl⟩
        rw [dif_pos hex]
        have hspec := Classical.choose_spec hex
        have h1 := mul_right_injective₀ eps_pos.ne' hspec
        have h2 : ((n.down + 1 : ℕ) : O) = ((Classical.choose hex + 1 : ℕ) : O) := by
          simpa [Nat.cast_add, Nat.cast_one] using h1
        have h3 : n.down + 1 = Classical.choose hex + 1 := Nat.cast_injective h2
        exact ULift.ext _ _ (by dsimp only; omega)
      right_inv := fun x => by
        dsimp only
        have hex : ∃ n : ℕ, x.1 = ε₀ * ((n : O) + 1) := by
          rcases (mem_nuSet_eps0_iff hR x.1).1 x.2.1 with h | heq
          · exact h
          · exact absurd (heq.trans hsup.symm) x.2.2.ne
        rw [dif_pos hex]
        exact Subtype.ext (Classical.choose_spec hex).symm
      map_rel_iff' := by
        intro a b
        change ε₀ * ((a.down : O) + 1) < ε₀ * ((b.down : O) + 1) ↔ a.down < b.down
        rw [mul_lt_mul_iff_right₀ eps_pos]
        have ha : ((a.down : O) + 1) = ((a.down + 1 : ℕ) : O) := by simp
        have hb : ((b.down : O) + 1) = ((b.down + 1 : ℕ) : O) := by simp
        rw [ha, hb, Nat.cast_lt]
        omega }
  have hmu : muVal rows ε₀ = ω := by
    apply Ordinal.lift_inj.{1, 0}.1
    rw [lift_muVal]
    have ht := Ordinal.type_eq.2 ⟨e⟩
    have hnat_lift : Ordinal.type (ULift.down ⁻¹'o ((· < ·) : ℕ → ℕ → Prop)) =
        Ordinal.lift.{1, 0} ω := by
      rw [← Ordinal.type_nat_lt]
      exact Ordinal.type_ulift _
    exact ht.symm.trans hnat_lift
  have htheta : theta2 rows ε₀ = ω + 1 := by
    rw [theta2_eq_muVal_add_one hR h1ε hε hIndε, hmu]
  have hnat : ∀ n : ℕ, nuVal rows ε₀ (n : O) = ε₀ * ((n : O) + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one]
      rw [nuVal_zero hR h1ε hε hIndε, kappaVal_eps0 hR]
    | succ n ih =>
      have hnlt : (n : O) < muVal rows ε₀ := hmu.symm ▸ Ordinal.natCast_lt_omega0 n
      have hsucc_eq : nuVal rows ε₀ ((n : O) + 1) = lh2 rows (nuVal rows ε₀ (n : O)) + ε₀ := by
        have h := nuVal_succ_eq_lh2_add_kappa hR h1ε hε hIndε hnlt
        rwa [kappaVal_eps0 hR] at h
      have hlh_n : lh2 rows (nuVal rows ε₀ (n : O)) = nuVal rows ε₀ (n : O) := by
        rcases n with _ | m
        · simp only [Nat.cast_zero]
          rw [lh2_nuVal_zero hR h1ε hε hIndε, nuVal_zero hR h1ε hε hIndε]
        · have hmlt : (m : O) < muVal rows ε₀ := hmu.symm ▸ Ordinal.natCast_lt_omega0 m
          simpa [Nat.cast_add, Nat.cast_one] using lh2_nuVal_succ_eq_self hR h1ε hε hIndε hmlt
      rw [Nat.cast_add, Nat.cast_one, hsucc_eq, hlh_n, ih, ← mul_add_one]
  have hnu_ω : nuVal rows ε₀ ω = ε₀ * ω := by
    calc nuVal rows ε₀ ω = nuVal rows ε₀ (muVal rows ε₀) := by rw [hmu]
      _ = sSup (NuSet rows ε₀) := nuVal_muVal_eq_sSup hR h1ε hε hIndε
      _ = ε₀ * ω := hsup
  have hlh2_ω : lh2 rows (nuVal rows ε₀ ω) = ε₀ * (ω + 1) := by
    rw [hnu_ω]
    have h1 := isLhK_two_lh2_of_mem_compI hR hε
      (nuVal_mem_nuSet hR h1ε hε hIndε (hmu.symm ▸ le_rfl) |> fun h => hnu_ω ▸ h.1)
    exact h1.unique (firstPair_min2_comp2_lh2 hR).2.2.2
  exact ⟨hmu, htheta, hnat, hnu_ω, hlh2_ω⟩

/-- `R1Calculator` (`< ε₀`) verification via `by decide`: at `1`, `ω`, `ω²`, and `ω^ω`,
the `≤₁`-endpoints satisfy `endpoint 1 = 1`, `endpoint ω = ω + 1`, `endpoint ω² = ω² + 2`,
`endpoint (ω^ω) = ω^ω + ω + 1`, confirming that below `ε₀` the `≤₁`-components have no
non-trivial `≤₂`-extension (`lh₂ = id`). -/
private def r1Note1 : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def r1Note2 : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def r1NoteW : ONote := ONote.oadd r1Note1 1 ONote.zero
private def r1NoteW1 : ONote := ONote.oadd r1Note1 1 r1Note1
private def r1NoteW2 : ONote := ONote.oadd r1Note2 1 ONote.zero
private def r1NoteW2Plus2 : ONote := ONote.oadd r1Note2 1 r1Note2
private def r1NoteWW : ONote := ONote.oadd r1NoteW 1 ONote.zero
private def r1NoteWWPlusW1 : ONote := ONote.oadd r1NoteW 1 r1NoteW1

theorem r1calc_below_eps0_checks :
    endpoint r1Note1 = r1Note1 ∧
    intervalCheck ⟨r1Note1, by decide⟩ ⟨r1Note1, by decide⟩ = true ∧
    endpoint r1NoteW = r1NoteW1 ∧
    intervalCheck ⟨r1NoteW, by decide⟩ ⟨r1NoteW1, by decide⟩ = true ∧
    endpoint r1NoteW2 = r1NoteW2Plus2 ∧
    intervalCheck ⟨r1NoteW2, by decide⟩ ⟨r1NoteW2Plus2, by decide⟩ = true ∧
    endpoint r1NoteWW = r1NoteWWPlusW1 ∧
    intervalCheck ⟨r1NoteWW, by decide⟩ ⟨r1NoteWWPlusW1, by decide⟩ = true := by decide

end Eps0Calibration

/-! ### 9. Axiom Audits -/

#print axioms dvd_of_rowTwo_dvd
#print axioms dvd_of_rowOne_dvd
#print axioms isLh_rowOne_eq_lhVal_of_dvd_min2
#print axioms nuSet_sSup_mem
#print axioms theta2_eq_muVal_add_one
#print axioms nuVal_isLimit_eq_iSup
#print axioms nuVal_succ_eq_lh2_add_kappa
#print axioms lh2_nuVal_succ_eq_self
#print axioms rowTwo_nuVal_iff_mem_blockJ_dvd
#print axioms noRow2Across_lh2_global
#print axioms row2_shift_iso
#print axioms nuVal_add_succ_and_muVal
#print axioms lh2_nuVal_add_succ
#print axioms muVal_addIndecomp
#print axioms omega0_le_muVal
#print axioms muVal_exists_opow
#print axioms firstRecurrence_row2_zero_one
#print axioms firstRecurrence_row2
#print axioms eps0_row2_calibration
#print axioms r1calc_below_eps0_checks

end LogicUnity.CrossRepo.RnCarlsonRow2Recurrence
