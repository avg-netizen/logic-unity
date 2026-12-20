import LogicUnity.CrossRepo.HeightRelInternalTest
import R1Calculator.Correctness

/-!
# HEIGHT (`C = W`, `Stops` & `Rich`): Unconditional All-Base Global Reach `rel1 ρ (chainCut ρ) y`,
Right-Divisibility of `rel2 ρ`, Finite `ρ`-Covering Below `chainCut ρ`, and Unrestricted All-Base
Relative Internal Test

Target: `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, `RoadmapHeight.internal_test`: `Stops` & `Rich`),
closing Scope Caveat #1 of `HeightRelInternalTest`.

### Main Results (all sorry-free, zero `native_decide`, standard axioms only)

1. **Right-divisibility of proper `rel2 ρ`-targets (arbitrary `0 < ρ`):**
   - `proper_rel2_dvd_right`: for every `0 < ρ` and every `a < b`, `rel2 ρ a b → ρ ∣ b`.
   - `firstTop_dvd`: `ρ ∣ firstTop ρ k` for every `0 < ρ` and `k : ℕ`.
   - `firstTop_wall`: `Wall (rel1 ρ) (firstTop ρ k)` for every `AddIndec ρ` and `k : ℕ`.

2. **Unconditional finite `ρ`-covering below `chainCut ρ` (arbitrary `AddIndec ρ`):**
   - `finset_rhoCovering_below_chainCut`: every finite `ρ`-closed set `Y : Finset O` admits a
     strictly positive `IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) g` landing strictly below
     `firstTop ρ (Y.image (fOp ρ 0)).card < chainCut ρ` (no `presents` or Carlson core theorem
     needed).

3. **Unconditional all-base global reach from `chainCut ρ` and finite multiples:**
   - `chainCut_rel1_all`: for every `AddIndec ρ` and every `y ≥ chainCut ρ`,
     `rel1 ρ (chainCut ρ) y`.
   - `chainCut_mul_nat_rel1_all`: for every `AddIndec ρ`, `n ≥ 1`, and `y ≥ chainCut ρ * n`,
     `rel1 ρ (chainCut ρ * (n : O)) y`.
   - `not_min1_above_chainCut`, `not_relStops_above_chainCut`, `not_wall_ge_chainCut`: no
     `Min1 (rel1 ρ)` or `RelStops ρ` strictly above `chainCut ρ`, and no `Wall (rel1 ρ)` at or
     above `chainCut ρ`.

4. **Unrestricted all-base `RelStops ρ` classification and relative `RoadmapHeight.internal_test`:**
   - `relStops_upper`: `RelStops ρ L → L ≤ chainCut ρ` for every `AddIndec ρ` and every `L : O`.
   - `relInternal_test_global`: `chainCut ρ = L ↔ RelRich ρ L ∧ RelStops ρ L` for every
     `AddIndec ρ` and every `L : O`.
   - `relStops_iff_global`: exact global classification of `RelStops ρ L` across all of `Ord`.
   - `chainCut_eq_infOp_internal_test` & `relStops_infOp_imp_le`: unconditional relative `C = W`
     (`chainCut τ = infOp τ`) internal test for every `AddIndec τ` (removing the
     `infOp τ ≤ chainCut τ * ω` hypothesis of `HeightRelInternalTest`).

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightRelChainCutGlobalReach

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open LogicUnity.CrossRepo.DotAnswerCoreWall
  (O rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel2_le_rel1 rel1_refl proper_rel1_dvd
   finite_base_no_proper_rel1 Cover Cof)
open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2
  (AddIndec IsRhoClosed IsRhoEmb IsRhoCovering fOp fOp_zero fOp_zero_le fOp_zero_eq_self_iff_dvd
   fOp_of_mul_add lemma_2_2_3_f0)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 Wall)
open LogicUnity.CrossRepo.DotWilkenHeight
  (nativeChainLast nativeChain_le_last rel2_refl RelativeChainTop
   relative_first_between relative_first_trans
   relative_fOp_shift_grid relative_fOp_below_grid relative_grid_restart)
open LogicUnity.CrossRepo.RelativeMinShift
  (no_rel1_across_min1 no_rel2_across_min1 min1_shift)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence (relKappa relKappa_mono)
open LogicUnity.CrossRepo.DotLinkSixRelativeWall (least_relative_chain_is_witnessed_wall)
open LogicUnity.CrossRepo.DotLinkSixCanonicalChains (firstTop firstTop_spec firstRoot)
open LogicUnity.CrossRepo.DotLinkSixRelativeChainCut
  (indexCut chainCut top_lt_cut chainCut_minimum kappa_indexCut_eq_chainCut)
open LogicUnity.CrossRepo.HeightStopsEpsilonBoundary (RelStops)
open LogicUnity.CrossRepo.HeightRelStopsThirdEps (min1_of_relStops)
open LogicUnity.CrossRepo.HeightRelStopsChainCut
  (relStops_chainCut relStops_le_chainCut_iff
   firstRoot_lt_firstTop_and_not_relStops_firstTop firstRoot_stops_spec)
open LogicUnity.CrossRepo.HeightRelInternalTest
  (chainCut_isPrincipal_add chainCut_pos chainCut_dvd RelRich
   relStops_upper_of_chainCut_rel1_all relInternal_test_global_of_chainCut_rel1_all)

/-! ### Section 1: Right-Divisibility of Proper `rel2 ρ`-Targets -/

section RightDivisibility

private lemma dvd_add_le_of_lt {ρ a b : O} (hρ : 0 < ρ) (ha : ρ ∣ a) (hb : ρ ∣ b) (hab : a < b) :
    a + ρ ≤ b := by
  rcases ha with ⟨q₁, rfl⟩
  rcases hb with ⟨q₂, rfl⟩
  have hq : q₁ < q₂ := (mul_lt_mul_iff_right₀ hρ).1 hab
  have hq1 : q₁ + 1 ≤ q₂ := Order.succ_le_of_lt hq
  calc
    ρ * q₁ + ρ = ρ * (q₁ + 1) := by rw [mul_add, mul_one]
    _ ≤ ρ * q₂ := mul_le_mul_right hq1 ρ

private lemma lt_fOp_zero_add {ρ u : O} (hρ : 0 < ρ) : u < fOp ρ 0 u + ρ := by
  rw [fOp_zero]
  have hmod : u % ρ < ρ := Ordinal.mod_lt u hρ.ne'
  calc
    u = ρ * (u / ρ) + u % ρ := (Ordinal.div_add_mod u ρ).symm
    _ < ρ * (u / ρ) + ρ := (add_lt_add_iff_left _).2 hmod

private lemma closed_singleton_dvd {ρ a : O} (hρ : 0 < ρ) (ha : ρ ∣ a) :
    IsRhoClosed ρ ({a} : Set O) := by
  refine (lemma_2_2_3_f0 hρ).2 ?_
  intro z hz
  have hza : z = a := hz
  subst hza
  rw [(fOp_zero_eq_self_iff_dvd hρ).2 ha]
  rfl

private lemma cover_empty_zero_of_dvd {ρ z : O} (hρ : 0 < ρ) (hz : ρ ∣ z) :
    Cover ρ (rel1 ρ) (rel2 ρ) ∅ ({0} : Finset O) (fun _ => z) := by
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, fun _ hx => by simp at hx⟩
  · simpa using closed_singleton_dvd hρ (dvd_zero ρ)
  · intro u hu v hv huv
    have hu0 : u = 0 := by simpa using hu
    have hv0 : v = 0 := by simpa using hv
    subst hu0; subst hv0; exact (lt_irrefl 0 huv).elim
  · intro u hu v hv i hi
    have hu0 : u = 0 := by simpa using hu
    have hv0 : v = 0 := by simpa using hv
    subst hu0; subst hv0
    have hf0 : fOp ρ i 0 = i := by
      have h := fOp_of_mul_add (ρ := ρ) (ξ := i) (ζ := 0) (ε := 0) hρ
      simpa using h
    have hfz : fOp ρ i z = z + i := by
      rcases hz with ⟨q, rfl⟩
      have h := fOp_of_mul_add (ρ := ρ) (ξ := i) (ζ := q) (ε := 0) hρ
      simpa using h
    rw [hf0, hfz]
    constructor
    · intro hi0; rw [hi0, add_zero]
    · intro hzi
      have hzi' : z + i = z + 0 := by simpa using hzi
      exact (add_right_inj z).1 hzi'
  · intro u hu v hv
    have hu0 : u = 0 := by simpa using hu
    have hv0 : v = 0 := by simpa using hv
    subst hu0; subst hv0
    exact ⟨fun _ => rel1_refl ρ z, fun _ => rel2_refl ρ z⟩

/-- **Cofinality of `ρ`-divisible points below any proper `rel1 ρ`-source:**
if `0 < ρ`, `a < b`, and `rel1 ρ a b`, then `Cof ρ (rel1 ρ) (rel2 ρ) ∅ {0} a`. -/
theorem cof_zero_of_proper_rel1 {ρ a b : O} (hρ : 0 < ρ) (hab : a < b) (h1 : rel1 ρ a b) :
    Cof ρ (rel1 ρ) (rel2 ρ) ∅ ({0} : Finset O) a := by
  have ha_dvd : ρ ∣ a := proper_rel1_dvd hρ hab h1
  intro u hu
  let d := fOp ρ 0 u
  have hd_le_u : d ≤ u := fOp_zero_le ρ u
  have hd_lt_a : d < a := hd_le_u.trans_lt hu
  have hd_dvd : ρ ∣ d := ⟨u / ρ, fOp_zero ρ u⟩
  let X : Finset O := {d}
  let Y : Finset O := {a}
  have hcl : IsRhoClosed ρ (↑(X ∪ Y) : Set O) := by
    refine (lemma_2_2_3_f0 hρ).2 ?_
    intro t ht
    have ht' : t = d ∨ t = a := by simpa [X, Y] using ht
    rcases ht' with rfl | rfl
    · simp [X, Y, (fOp_zero_eq_self_iff_dvd hρ).2 hd_dvd]
    · simp [X, Y, (fOp_zero_eq_self_iff_dvd hρ).2 ha_dvd]
  obtain ⟨g, hcov, hsep, hlt, _⟩ := (rel1_spec.1 h1).2 X Y
    (by simpa [X] using hd_lt_a) (by simpa [Y] using hab) hcl
  have hga_lt : g a < a := hlt a (by simp [Y])
  have hd_lt_ga : d < g a := hsep d (by simp [X]) a (by simp [Y])
  have hga_dvd : ρ ∣ g a := by
    have hf0 := (hcov.1.2.1.2 a (by simp [X, Y]) a (by simp [X, Y]) 0 hρ).1
      ((fOp_zero_eq_self_iff_dvd hρ).2 ha_dvd)
    exact (fOp_zero_eq_self_iff_dvd hρ).1 hf0
  have hu_lt_ga : u < g a :=
    (lt_fOp_zero_add hρ).trans_le (dvd_add_le_of_lt hρ hd_dvd hga_dvd hd_lt_ga)
  refine ⟨fun _ => g a, cover_empty_zero_of_dvd hρ hga_dvd, ?_⟩
  intro y hy
  have hy0 : y = 0 := by simpa using hy
  subst hy0
  exact ⟨hu_lt_ga, hga_lt⟩

/-- **Right-divisibility of proper `rel2 ρ`-targets (unconditional, all `0 < ρ`):**
if `a < b` and `rel2 ρ a b`, then `ρ ∣ b`. -/
theorem proper_rel2_dvd_right {ρ a b : O} (hρ : 0 < ρ) (hab : a < b) (h2 : rel2 ρ a b) :
    ρ ∣ b := by
  have h1 : rel1 ρ a b := rel2_le_rel1 h2
  have ha_pos : (0 : O) < a := by
    rcases eq_zero_or_pos a with rfl | hpos
    · exfalso
      have h0 : ρ * ((0 : ℕ) : O) = 0 := by simp
      exact finite_base_no_proper_rel1 hρ 0 (by simpa [h0] using hab) (by simpa [h0] using h1)
    · exact hpos
  have hcof_a : Cof ρ (rel1 ρ) (rel2 ρ) ∅ ({0} : Finset O) a :=
    cof_zero_of_proper_rel1 hρ hab h1
  have hcof_b : Cof ρ (rel1 ρ) (rel2 ρ) ∅ ({0} : Finset O) b := by
    refine (rel2_spec.1 h2).2.1 ∅ ({0} : Finset O)
      (fun _ hx => by simp at hx)
      (fun y hy => by simp at hy; rw [hy]; exact ha_pos)
      (by
        refine (lemma_2_2_3_f0 hρ).2 ?_
        intro z hz; simp at hz)
      (by simpa using closed_singleton_dvd hρ (dvd_zero ρ))
      (fun _ hx => by simp at hx)
      hcof_a
  by_contra hndvd
  let u := fOp ρ 0 b
  have hu_lt : u < b :=
    lt_of_le_of_ne (fOp_zero_le ρ b) (fun heq => hndvd ((fOp_zero_eq_self_iff_dvd hρ).1 heq))
  obtain ⟨h, hcov, hbd⟩ := hcof_b u hu_lt
  have h0_mem : (0 : O) ∈ (∅ ∪ ({0} : Finset O) : Finset O) := by simp
  have hh0_dvd : ρ ∣ h 0 := by
    have hf0 := (hcov.1.2.1.2 0 h0_mem 0 h0_mem 0 hρ).1
      ((fOp_zero_eq_self_iff_dvd hρ).2 (dvd_zero ρ))
    exact (fOp_zero_eq_self_iff_dvd hρ).1 hf0
  have hu_dvd : ρ ∣ u := ⟨b / ρ, fOp_zero ρ b⟩
  have ⟨hu_lt_h0, hh0_lt_b⟩ := hbd 0 (by simp)
  have hle : u + ρ ≤ h 0 := dvd_add_le_of_lt hρ hu_dvd hh0_dvd hu_lt_h0
  exact (lt_fOp_zero_add hρ).not_ge (hh0_lt_b.le.trans' hle)

/-- Every `firstTop ρ k` is divisible by `ρ` (unconditional, all `0 < ρ`). -/
theorem firstTop_dvd {ρ : O} (hρ : 0 < ρ) (k : ℕ) : ρ ∣ firstTop ρ k := by
  obtain ⟨f, hS, hE, hlast⟩ := (firstTop_spec hρ k).1
  have h0_lt : (0 : Fin (k + 2)) < nativeChainLast (n := k) := by
    change 0 < k + 1; exact Nat.succ_pos k
  have hlt : f 0 < firstTop ρ k := by rw [← hlast]; exact hS h0_lt
  have h2 : rel2 ρ (f 0) (firstTop ρ k) := by
    rw [← hlast]; exact hE 0 (nativeChainLast (n := k)) (nativeChain_le_last 0)
  exact proper_rel2_dvd_right hρ hlt h2

/-- Every `firstTop ρ k` is a `Wall (rel1 ρ)` (unconditional, all `AddIndec ρ`). -/
theorem firstTop_wall {ρ : O} (p : AddIndec ρ) (k : ℕ) : Wall (rel1 ρ) (firstTop ρ k) := by
  have hwl := (least_relative_chain_is_witnessed_wall p.pos (firstTop_spec p.pos k)).1
  have hr_min : Min1 (rel1 ρ) (firstRoot ρ k) := (firstRoot_stops_spec p k).2.1
  have hr_lt : firstRoot ρ k < firstTop ρ k :=
    (firstRoot_lt_firstTop_and_not_relStops_firstTop p k).1
  intro u hu y hy hr
  rcases lt_or_ge u (firstRoot ρ k) with hlt | hge
  · exact no_rel1_across_min1 hr_min hlt (hr_lt.le.trans hy.le) hr
  · have hru : rel1 ρ (firstRoot ρ k) u := relative_first_between hge hu hwl.1
    exact hy.not_ge (hwl.2 (relative_first_trans p.pos hru hr))

end RightDivisibility

/-! ### Section 2: Unconditional Finite `ρ`-Covering Below `chainCut ρ` -/

section FiniteRhoCovering

/-- **Unconditional finite `ρ`-covering below `chainCut ρ` (arbitrary `AddIndec ρ`):**
every finite `ρ`-closed set `Y : Finset O` admits a strictly positive
`IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) g` landing strictly below
`firstTop ρ (Y.image (fOp ρ 0)).card < chainCut ρ`. -/
theorem finset_rhoCovering_below_chainCut {ρ : O} (p : AddIndec ρ) (Y : Finset O)
    (hcl : IsRhoClosed ρ (↑Y : Set O)) :
    ∃ g : O → O,
      IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) g ∧
      (∀ z ∈ Y, 0 < g z) ∧
      (∀ z ∈ Y, g z < firstTop ρ (Y.image (fOp ρ 0)).card) := by
  let D : Finset O := Y.image (fOp ρ 0)
  let k : ℕ := D.card
  let e : Fin k ≃o D := D.orderIsoOfFin rfl
  obtain ⟨h, hS, hE, hlast⟩ := (firstTop_spec p.pos k).1
  have hh_dvd : ∀ i : Fin (k + 2), ρ ∣ h i := fun i => by
    rcases eq_or_lt_of_le (nativeChain_le_last i) with heq | hlt
    · rw [heq, hlast]; exact firstTop_dvd p.pos k
    · exact proper_rel1_dvd p.pos (hS hlt) (rel2_le_rel1 (hE i _ (nativeChain_le_last i)))
  have hh_pos : ∀ i : Fin (k + 2), 0 < h i := fun i => by
    rcases eq_or_lt_of_le (nativeChain_le_last i) with heq | hlt
    · rw [heq]
      have h0 : (0 : Fin (k + 2)) < nativeChainLast (n := k) := by
        change 0 < k + 1; exact Nat.succ_pos k
      exact (zero_le (a := h 0)).trans_lt (hS h0)
    · rcases eq_zero_or_pos (h i) with h0 | hpos
      · exfalso
        have hmul0 : ρ * ((0 : ℕ) : O) = 0 := by simp
        have h1 : rel1 ρ (h i) (h (nativeChainLast (n := k))) :=
          rel2_le_rel1 (hE i _ (nativeChain_le_last i))
        exact finite_base_no_proper_rel1 p.pos 0
          (by simpa [hmul0, h0] using hS hlt) (by simpa [hmul0, h0] using h1)
      · exact hpos
  let idx : ∀ z ∈ Y, Fin k := fun z hz =>
    e.symm ⟨fOp ρ 0 z, Finset.mem_image.2 ⟨z, hz, rfl⟩⟩
  have hidx_eq : ∀ z (hz : z ∈ Y), (e (idx z hz)).1 = fOp ρ 0 z := fun z hz => by
    simp [idx]
  have hf0_mono : ∀ {a b : O}, a ≤ b → fOp ρ 0 a ≤ fOp ρ 0 b := by
    intro a b hab
    have hdiv : a / ρ ≤ b / ρ := by
      by_contra hlt
      have hlt' : b / ρ < a / ρ := lt_of_not_ge hlt
      have hsucc : b / ρ + 1 ≤ a / ρ := Order.succ_le_of_lt hlt'
      have hb_lt : b < ρ * (b / ρ + 1) := by
        rw [mul_add_one, ← fOp_zero]
        exact lt_fOp_zero_add p.pos
      have hle : ρ * (b / ρ + 1) ≤ a :=
        (mul_le_mul_right hsucc ρ).trans (by rw [← fOp_zero]; exact fOp_zero_le ρ a)
      exact (hb_lt.trans_le (hle.trans hab)).false
    rw [fOp_zero, fOp_zero]
    exact mul_le_mul_right hdiv ρ
  let g : O → O := fun z =>
    if hz : z ∈ Y then h ⟨(idx z hz).val, by omega⟩ + z % ρ else 0
  have hg_def : ∀ z (hz : z ∈ Y),
      g z = h ⟨(idx z hz).val, by omega⟩ + z % ρ := fun z hz => by
    simp [g, hz]
  have hblock_lt : ∀ z (hz : z ∈ Y),
      g z < h ⟨(idx z hz).val + 1, by omega⟩ := fun z hz => by
    rw [hg_def z hz]
    have hi_lt : (⟨(idx z hz).val, by omega⟩ : Fin (k + 2)) <
        ⟨(idx z hz).val + 1, by omega⟩ := Nat.lt_succ_self _
    have hstep := dvd_add_le_of_lt p.pos (hh_dvd _) (hh_dvd _) (hS hi_lt)
    exact ((add_lt_add_iff_left _).2 (Ordinal.mod_lt z p.pos.ne')).trans_le hstep
  have hg_mono : ∀ u ∈ Y, ∀ v ∈ Y, u < v → g u < g v := by
    intro u hu v hv huv
    have hfu_le_fv : fOp ρ 0 u ≤ fOp ρ 0 v := hf0_mono huv.le
    have hidx_le : idx u hu ≤ idx v hv := by
      rw [← e.le_iff_le]
      change (e (idx u hu)).1 ≤ (e (idx v hv)).1
      rw [hidx_eq u hu, hidx_eq v hv]
      exact hfu_le_fv
    rcases hidx_le.eq_or_lt with heq | hlt
    · have hfu_eq : fOp ρ 0 u = fOp ρ 0 v := by
        rw [← hidx_eq u hu, ← hidx_eq v hv, heq]
      have hmod_lt : u % ρ < v % ρ := by
        apply (add_lt_add_iff_left (fOp ρ 0 u)).1
        simp only [fOp_zero] at hfu_eq ⊢
        calc
          ρ * (u / ρ) + u % ρ = u := Ordinal.div_add_mod u ρ
          _ < v := huv
          _ = ρ * (v / ρ) + v % ρ := (Ordinal.div_add_mod v ρ).symm
          _ = ρ * (u / ρ) + v % ρ := by rw [← hfu_eq]
      have hfin : (⟨(idx u hu).val, by omega⟩ : Fin (k + 2)) =
          ⟨(idx v hv).val, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
      rw [hg_def u hu, hg_def v hv, hfin]
      exact (add_lt_add_iff_left _).2 hmod_lt
    · have hle_succ : (⟨(idx u hu).val + 1, by omega⟩ : Fin (k + 2)) ≤
          ⟨(idx v hv).val, by omega⟩ := Nat.succ_le_of_lt hlt
      calc
        g u < h ⟨(idx u hu).val + 1, by omega⟩ := hblock_lt u hu
        _ ≤ h ⟨(idx v hv).val, by omega⟩ := hS.monotone hle_succ
        _ ≤ h ⟨(idx v hv).val, by omega⟩ + v % ρ := le_self_add
        _ = g v := (hg_def v hv).symm
  refine ⟨g, ⟨hcl, ⟨hg_mono, ?_⟩, ?_⟩, ?_, ?_⟩
  · -- `fOp ρ` preservation on `Y`
    intro u hu v hv ξ hξ
    have hmod_u : u % ρ < ρ := Ordinal.mod_lt u p.pos.ne'
    have hmod_v : v % ρ < ρ := Ordinal.mod_lt v p.pos.ne'
    have hfu_eq : fOp ρ ξ u = if u % ρ = 0 then fOp ρ 0 u + ξ else fOp ρ 0 u := by
      have h1 := fOp_of_mul_add (ρ := ρ) (ξ := ξ) (ζ := u / ρ) (ε := u % ρ) hmod_u
      rw [Ordinal.div_add_mod u ρ, ← fOp_zero] at h1
      exact h1
    have hgu_dvd : ρ ∣ h ⟨(idx u hu).val, by omega⟩ := hh_dvd _
    have hgv_dvd : ρ ∣ h ⟨(idx v hv).val, by omega⟩ := hh_dvd _
    rcases hgu_dvd with ⟨qu, hqu⟩
    rcases hgv_dvd with ⟨qv, hqv⟩
    have hfgu_eq : fOp ρ ξ (g u) =
        if u % ρ = 0 then h ⟨(idx u hu).val, by omega⟩ + ξ else h ⟨(idx u hu).val, by omega⟩ := by
      rw [hg_def u hu, hqu]
      exact fOp_of_mul_add (ρ := ρ) (ξ := ξ) (ζ := qu) (ε := u % ρ) hmod_u
    have huniq : ∀ (a b r₁ r₂ : O), ρ ∣ a → ρ ∣ b → r₁ < ρ → r₂ < ρ →
        (a + r₁ = b + r₂ ↔ a = b ∧ r₁ = r₂) := by
      intro a b r₁ r₂ ⟨qa, hqa⟩ ⟨qb, hqb⟩ hr₁ hr₂
      subst hqa hqb
      constructor
      · intro heq
        have hq1 := (RnCarlson2016Part1Sec2.div_rem_unique hr₁ heq.symm).1
        have hq2 := (RnCarlson2016Part1Sec2.div_rem_unique hr₂ (rfl : ρ * qb + r₂ = ρ * qb + r₂)).1
        have hqeq : qa = qb := hq1.trans hq2.symm
        subst hqeq
        exact ⟨rfl, (add_right_inj (ρ * qa)).1 heq⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    have heq_base : fOp ρ 0 u = fOp ρ 0 v ↔
        h ⟨(idx u hu).val, by omega⟩ = h ⟨(idx v hv).val, by omega⟩ := by
      constructor
      · intro hbase
        have hidx_eq' : idx u hu = idx v hv := by
          apply e.injective
          exact Subtype.ext (by rw [hidx_eq u hu, hidx_eq v hv, hbase])
        have hfin : (⟨(idx u hu).val, by omega⟩ : Fin (k + 2)) =
            ⟨(idx v hv).val, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin k → ℕ) hidx_eq')
        rw [hfin]
      · intro hh_eq
        have hfin : (⟨(idx u hu).val, by omega⟩ : Fin (k + 2)) =
            ⟨(idx v hv).val, by omega⟩ := hS.injective hh_eq
        have hidx_eq' : idx u hu = idx v hv := Fin.ext (by simpa using congrArg Fin.val hfin)
        rw [← hidx_eq u hu, ← hidx_eq v hv, hidx_eq']
    rw [hfu_eq, hfgu_eq, hg_def v hv]
    have hv_decomp : v = fOp ρ 0 v + v % ρ := by
      rw [fOp_zero]; exact (Ordinal.div_add_mod v ρ).symm
    have hfu_dvd : ρ ∣ fOp ρ 0 u := ⟨u / ρ, fOp_zero ρ u⟩
    have hfv_dvd : ρ ∣ fOp ρ 0 v := ⟨v / ρ, fOp_zero ρ v⟩
    by_cases hru : u % ρ = 0
    · simp only [hru, ↓reduceIte]
      conv_lhs => rw [hv_decomp]
      rw [huniq _ _ _ _ hfu_dvd hfv_dvd hξ hmod_v,
          huniq _ _ _ _ ⟨qu, hqu⟩ ⟨qv, hqv⟩ hξ hmod_v, heq_base]
    · simp only [hru, ↓reduceIte]
      conv_lhs => rw [hv_decomp, ← add_zero (fOp ρ 0 u)]
      conv_rhs => rw [← add_zero (h ⟨(idx u hu).val, by omega⟩)]
      rw [huniq _ _ _ _ hfu_dvd hfv_dvd p.pos hmod_v,
          huniq _ _ _ _ ⟨qu, hqu⟩ ⟨qv, hqv⟩ p.pos hmod_v, heq_base]
  · -- `rel1 ρ` and `rel2 ρ` forward preservation on `Y`
    intro u hu v hv
    constructor
    · intro h1
      rcases (rel1_le h1).eq_or_lt with rfl | huv
      · exact rel1_refl ρ _
      · have hu_dvd : ρ ∣ u := proper_rel1_dvd p.pos huv h1
        have hu_mod : u % ρ = 0 := (Ordinal.dvd_iff_mod_eq_zero).1 hu_dvd
        have hgu_eq : g u = h ⟨(idx u hu).val, by omega⟩ := by
          rw [hg_def u hu, hu_mod, add_zero]
        have hfu_le_fv : fOp ρ 0 u ≤ fOp ρ 0 v := hf0_mono huv.le
        have hidx_le : idx u hu ≤ idx v hv := by
          rw [← e.le_iff_le]
          change (e (idx u hu)).1 ≤ (e (idx v hv)).1
          rw [hidx_eq u hu, hidx_eq v hv]
          exact hfu_le_fv
        have hgu_le_gv : g u ≤ g v := (hg_mono u hu v hv huv).le
        have hgv_le : g v ≤ h ⟨(idx v hv).val + 1, by omega⟩ := (hblock_lt v hv).le
        have hle_fin : (⟨(idx u hu).val, by omega⟩ : Fin (k + 2)) ≤
            ⟨(idx v hv).val + 1, by omega⟩ := by
          change (idx u hu).val ≤ (idx v hv).val + 1
          exact Nat.le_succ_of_le hidx_le
        have h1_chain : rel1 ρ (h ⟨(idx u hu).val, by omega⟩)
            (h ⟨(idx v hv).val + 1, by omega⟩) :=
          rel2_le_rel1 (hE _ _ hle_fin)
        rw [hgu_eq] at hgu_le_gv ⊢
        exact relative_first_between hgu_le_gv hgv_le h1_chain
    · intro h2
      rcases (rel2_le h2).eq_or_lt with rfl | huv
      · exact rel2_refl ρ _
      · have hu_dvd : ρ ∣ u := proper_rel1_dvd p.pos huv (rel2_le_rel1 h2)
        have hv_dvd : ρ ∣ v := proper_rel2_dvd_right p.pos huv h2
        have hu_mod : u % ρ = 0 := (Ordinal.dvd_iff_mod_eq_zero).1 hu_dvd
        have hv_mod : v % ρ = 0 := (Ordinal.dvd_iff_mod_eq_zero).1 hv_dvd
        have hgu_eq : g u = h ⟨(idx u hu).val, by omega⟩ := by
          rw [hg_def u hu, hu_mod, add_zero]
        have hgv_eq : g v = h ⟨(idx v hv).val, by omega⟩ := by
          rw [hg_def v hv, hv_mod, add_zero]
        have hfu_le_fv : fOp ρ 0 u ≤ fOp ρ 0 v := hf0_mono huv.le
        have hidx_le : idx u hu ≤ idx v hv := by
          rw [← e.le_iff_le]
          change (e (idx u hu)).1 ≤ (e (idx v hv)).1
          rw [hidx_eq u hu, hidx_eq v hv]
          exact hfu_le_fv
        rw [hgu_eq, hgv_eq]
        exact hE _ _ (show (⟨(idx u hu).val, by omega⟩ : Fin (k + 2)) ≤
          ⟨(idx v hv).val, by omega⟩ from hidx_le)
  · -- `0 < g z`
    intro z hz
    rw [hg_def z hz]
    exact (hh_pos _).trans_le le_self_add
  · -- `g z < firstTop ρ k`
    intro z hz
    have hle_last : (⟨(idx z hz).val + 1, by omega⟩ : Fin (k + 2)) ≤
        nativeChainLast (n := k) := by
      change (idx z hz).val + 1 ≤ k + 1
      omega
    calc
      g z < h ⟨(idx z hz).val + 1, by omega⟩ := hblock_lt z hz
      _ ≤ h (nativeChainLast (n := k)) := hS.monotone hle_last
      _ = firstTop ρ k := hlast

end FiniteRhoCovering

/-! ### Section 3: Unconditional All-Base Global Reach from `chainCut ρ` -/

section GlobalReachAllBase

/-- **Unconditional all-base global reach from `chainCut ρ`:**
for every `AddIndec ρ` and every ordinal `y ≥ chainCut ρ`, `rel1 ρ (chainCut ρ) y`. -/
theorem chainCut_rel1_all {ρ y : O} (p : AddIndec ρ) (hy : chainCut ρ ≤ y) :
    rel1 ρ (chainCut ρ) y := by
  let c := chainCut ρ
  have hc_dvd : ρ ∣ c := chainCut_dvd p
  have hc_min : Min1 (rel1 ρ) c := chainCut_minimum p
  have hc_add : IsPrincipal (· + ·) c := chainCut_isPrincipal_add p
  refine rel1_spec.2 ⟨hy, ?_⟩
  intro X Y hX hY hcl
  have hY_closed : IsRhoClosed ρ (↑Y : Set O) := by
    refine (lemma_2_2_3_f0 p.pos).2 ?_
    intro z hz
    have hz_ge : c ≤ z := (hY z hz).1
    have hfz_ge : c ≤ fOp ρ 0 z := by
      rw [← Ordinal.add_sub_cancel_of_le hz_ge, relative_fOp_shift_grid p.pos hc_dvd]
      exact le_self_add
    have hfz_mem : fOp ρ 0 z ∈ (↑(X ∪ Y) : Set O) :=
      (lemma_2_2_3_f0 p.pos).1 hcl z (Finset.mem_union_right X hz)
    rcases Finset.mem_union.1 hfz_mem with hfzX | hfzY
    · exact absurd ((hX _ hfzX).trans_le hfz_ge) (lt_irrefl _)
    · exact hfzY
  have hX_bound : ∃ d : ℕ, ∀ x ∈ X, x < firstTop ρ d := by
    by_cases hne : X.Nonempty
    · let m := X.max' hne
      have hm : m < c := hX m (Finset.max'_mem X hne)
      obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.1 hm
      exact ⟨d, fun x hx => (Finset.le_max' X x hx).trans_lt hd⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨d, hd⟩ := hX_bound
  let H := firstTop ρ d
  have hH_lt : H < c := top_lt_cut p.pos d
  have hH_dvd : ρ ∣ H := firstTop_dvd p.pos d
  have hH_wall : Wall (rel1 ρ) H := firstTop_wall p d
  obtain ⟨g, hcovY, hg_pos, hg_lt_top⟩ := finset_rhoCovering_below_chainCut p Y hY_closed
  have hg_lt_c : ∀ z ∈ Y, g z < c := fun z hz =>
    (hg_lt_top z hz).trans (top_lt_cut p.pos _)
  let f : O → O := fun z => if z < c then z else H + g z
  have hfX : ∀ x ∈ X, f x = x := fun x hx => if_pos (hX x hx)
  have hfY : ∀ z ∈ Y, f z = H + g z := fun z hz => if_neg (hY z hz).1.not_gt
  have hsep : ∀ x ∈ X, ∀ z ∈ Y, x < f z := fun x hx z hz => by
    rw [hfY z hz]
    exact (hd x hx).trans (lt_add_of_pos_right H (hg_pos z hz))
  have hY_lt : ∀ z ∈ Y, f z < c := fun z hz => by
    rw [hfY z hz]
    exact hc_add hH_lt (hg_lt_c z hz)
  have hcov : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑(X ∪ Y) : Set O) f := by
    refine ⟨hcl, ⟨?_, ?_⟩, ?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_union.1 hu with huX | huY <;> rcases Finset.mem_union.1 hv with hvX | hvY
      · rw [hfX u huX, hfX v hvX]; exact huv
      · rw [hfX u huX]; exact hsep u huX v hvY
      · exact absurd ((hY u huY).1.trans_lt (huv.trans (hX v hvX))) (lt_irrefl c)
      · rw [hfY u huY, hfY v hvY]
        exact (add_lt_add_iff_left H).2 (hcovY.2.1.1 huY hvY huv)
    · intro u hu v hv i hi
      rcases Finset.mem_union.1 hu with huX | huY <;> rcases Finset.mem_union.1 hv with hvX | hvY
      · rw [hfX u huX, hfX v hvX]
      · rw [hfX u huX, hfY v hvY]
        have h1 : fOp ρ i u < c := relative_fOp_below_grid p.pos hc_dvd hi (hX u huX)
        have h2 : fOp ρ i u < H := relative_fOp_below_grid p.pos hH_dvd hi (hd u huX)
        exact iff_of_false (h1.trans_le (hY v hvY).1).ne (h2.trans_le le_self_add).ne
      · rw [hfY u huY, hfX v hvX]
        have h1 : c ≤ fOp ρ i u := by
          rw [← Ordinal.add_sub_cancel_of_le (hY u huY).1, relative_fOp_shift_grid p.pos hc_dvd]
          exact le_self_add
        have h2 : H ≤ fOp ρ i (H + g u) := by
          rw [relative_fOp_shift_grid p.pos hH_dvd]
          exact le_self_add
        exact iff_of_false ((hX v hvX).trans_le h1).ne.symm ((hd v hvX).trans_le h2).ne.symm
      · rw [hfY u huY, hfY v hvY, relative_fOp_shift_grid p.pos hH_dvd, add_right_inj]
        exact hcovY.2.1.2 u huY v hvY i hi
    · intro u hu v hv
      rcases Finset.mem_union.1 hu with huX | huY <;> rcases Finset.mem_union.1 hv with hvX | hvY
      · rw [hfX u huX, hfX v hvX]; exact ⟨id, id⟩
      · exact ⟨fun h => (no_rel1_across_min1 hc_min (hX u huX) (hY v hvY).1 h).elim,
               fun h => (no_rel2_across_min1 hc_min (hX u huX) (hY v hvY).1 h).elim⟩
      · exact ⟨fun h => ((hX v hvX).not_ge ((hY u huY).1.trans (rel1_le h))).elim,
               fun h => ((hX v hvX).not_ge ((hY u huY).1.trans (rel2_le h))).elim⟩
      · rw [hfY u huY, hfY v hvY]
        have hres := relative_grid_restart p.pos hH_dvd hH_wall (g u) (g v)
        have h12 := hcovY.2.2 u huY v hvY
        exact ⟨fun h => hres.1.2 (h12.1 h), fun h => hres.2.2 (h12.2 h)⟩
  exact ⟨f, ⟨hcov, hfX⟩, hsep, hY_lt, fun _ _ => trivial⟩

private lemma chainCut_mul_succ_eq (ρ : O) (n : ℕ) :
    chainCut ρ * ((n + 1 : ℕ) : O) = chainCut ρ + chainCut ρ * (n : O) := by
  have hcomm : (1 : O) + (n : O) = ((n + 1 : ℕ) : O) := by norm_cast; omega
  rw [← hcomm, mul_add, mul_one]

/-- **Unconditional all-base global reach from every finite multiple `chainCut ρ * (n + 1)`:**
for every `AddIndec ρ`, `n : ℕ`, and `y ≥ chainCut ρ * (n + 1)`,
`rel1 ρ (chainCut ρ * (n + 1)) y`. -/
theorem chainCut_mul_nat_rel1_all {ρ : O} (p : AddIndec ρ) :
    ∀ (n : ℕ) {y : O}, chainCut ρ * ((n + 1 : ℕ) : O) ≤ y →
      rel1 ρ (chainCut ρ * ((n + 1 : ℕ) : O)) y
  | 0, y, hy => by
    simp only [Nat.zero_add, Nat.cast_one, mul_one] at hy ⊢
    exact chainCut_rel1_all p hy
  | n + 1, y, hy => by
    rw [chainCut_mul_succ_eq ρ (n + 1)] at hy ⊢
    have hc_le : chainCut ρ ≤ y := le_self_add.trans hy
    have hsub_ge : chainCut ρ * ((n + 1 : ℕ) : O) ≤ y - chainCut ρ := by
      apply (add_le_add_iff_left (chainCut ρ)).1
      rwa [Ordinal.add_sub_cancel_of_le hc_le]
    have hpos : (0 : O) < chainCut ρ * ((n + 1 : ℕ) : O) :=
      mul_pos (chainCut_pos p) (by exact_mod_cast Nat.succ_pos n)
    have hih := chainCut_mul_nat_rel1_all p n hsub_ge
    have hshift := (min1_shift p.pos (chainCut_dvd p) (chainCut_minimum p)
      (y - chainCut ρ) (chainCut ρ * ((n + 1 : ℕ) : O)) hpos).1.2 hih
    rwa [Ordinal.add_sub_cancel_of_le hc_le] at hshift

/-- **No `Min1 (rel1 ρ)` strictly above `chainCut ρ` (unconditional, all `AddIndec ρ`).** -/
theorem not_min1_above_chainCut {ρ L : O} (p : AddIndec ρ) (h : chainCut ρ < L) :
    ¬ Min1 (rel1 ρ) L := fun hmin =>
  hmin (chainCut ρ) h (chainCut_rel1_all p h.le)

/-- **No `RelStops ρ` strictly above `chainCut ρ` (unconditional, all `AddIndec ρ`).** -/
theorem not_relStops_above_chainCut {ρ L : O} (p : AddIndec ρ) (h : chainCut ρ < L) :
    ¬ RelStops ρ L := fun hS =>
  not_min1_above_chainCut p h (min1_of_relStops hS)

/-- **No `Wall (rel1 ρ)` at or above `chainCut ρ` (unconditional, all `AddIndec ρ`).** -/
theorem not_wall_ge_chainCut {ρ H : O} (p : AddIndec ρ) (h : chainCut ρ ≤ H) :
    ¬ Wall (rel1 ρ) H := fun hW =>
  hW (chainCut ρ) h (H + 1) (lt_add_one H) (chainCut_rel1_all p (h.trans (lt_add_one H).le))

end GlobalReachAllBase

/-! ### Section 4: Unrestricted All-Base `RelStops ρ` Classification and Relative Internal Test -/

section UnrestrictedInternalTest

/-- **Unconditional all-base global upper bound for `RelStops ρ`:**
for every `AddIndec ρ` and every `L : O`, `RelStops ρ L → L ≤ chainCut ρ`. -/
theorem relStops_upper {ρ : O} (p : AddIndec ρ) (L : O) (hS : RelStops ρ L) :
    L ≤ chainCut ρ :=
  relStops_upper_of_chainCut_rel1_all (fun _ hy => chainCut_rel1_all p hy) L hS

/-- **Unconditional global all-base relative internal test:**
for every `AddIndec ρ` and every `L : O`,
`chainCut ρ = L ↔ RelRich ρ L ∧ RelStops ρ L`. -/
theorem relInternal_test_global {ρ : O} (p : AddIndec ρ) (L : O) :
    chainCut ρ = L ↔ RelRich ρ L ∧ RelStops ρ L :=
  relInternal_test_global_of_chainCut_rel1_all p (fun _ hy => chainCut_rel1_all p hy) L

/-- **Exact global classification of `RelStops ρ L` across all of `Ord` (all `AddIndec ρ`):**
`RelStops ρ L` holds iff `L = 0`, `L = chainCut ρ`, or `L = relKappa ρ ξ` for a unique limit
ordinal `ξ < indexCut ρ p`. -/
theorem relStops_iff_global {ρ : O} (p : AddIndec ρ) (L : O) :
    RelStops ρ L ↔
      L = 0 ∨ L = chainCut ρ ∨
        ∃! ξ : O, ξ < indexCut ρ p ∧ IsSuccLimit ξ ∧ relKappa ρ ξ = L := by
  constructor
  · intro hS
    exact (relStops_le_chainCut_iff p (relStops_upper p L hS)).1 hS
  · rintro (rfl | rfl | ⟨ξ, ⟨hξcut, hξlim, rfl⟩, huniq⟩)
    · exact (relStops_le_chainCut_iff p zero_le).2 (.inl rfl)
    · exact (relStops_chainCut p).2.2
    · have hK := kappa_indexCut_eq_chainCut p
      have hle : relKappa ρ ξ ≤ chainCut ρ := by
        rw [← hK.2]
        exact relKappa_mono hK.1 hξcut.le
      exact (relStops_le_chainCut_iff p hle).2 (.inr (.inr ⟨ξ, ⟨hξcut, hξlim, rfl⟩, huniq⟩))

/-- **Unconditional Wilken base `τ ∈ E₁` relative `C = W` internal test (no `chainCut τ * ω` cap):**
for every `AddIndec τ`, `chainCut τ = infOp τ ↔ RelRich τ (infOp τ) ∧ RelStops τ (infOp τ)`. -/
theorem chainCut_eq_infOp_internal_test {τ : O} (p : AddIndec τ) :
    chainCut τ = infOp τ ↔ RelRich τ (infOp τ) ∧ RelStops τ (infOp τ) :=
  relInternal_test_global p (infOp τ)

/-- **Unconditional Wilken base `τ ∈ E₁` `Stops` upper bound:**
`RelStops τ (infOp τ) → infOp τ ≤ chainCut τ`. -/
theorem relStops_infOp_imp_le {τ : O} (p : AddIndec τ) (hS : RelStops τ (infOp τ)) :
    infOp τ ≤ chainCut τ :=
  relStops_upper p (infOp τ) hS

end UnrestrictedInternalTest

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private abbrev NFNote := {x : ONote // x.NF}

private def nFive : NFNote := ⟨.oadd .zero 5 .zero, by decide⟩
private def nSix : NFNote := ⟨.oadd .zero 6 .zero, by decide⟩
private def nSeven : NFNote := ⟨.oadd .zero 7 .zero, by decide⟩
private def nOmegaFive : NFNote := ⟨.oadd nFive.val 1 .zero, by decide⟩
private def nOmegaSix : NFNote := ⟨.oadd nSix.val 1 .zero, by decide⟩
private def nOmegaPowOmegaFive : NFNote := ⟨.oadd nOmegaFive.val 1 .zero, by decide⟩
private def nOmegaPowOmegaSix : NFNote := ⟨.oadd nOmegaSix.val 1 .zero, by decide⟩

/-- Verified `< ε₀` endpoint: `endpoint (ω^(ω⁵)) = ω^(ω⁵) + ω⁵ + 5`. -/
theorem r1calc_omegaPow_omegaFive_endpoint :
    endpoint nOmegaPowOmegaFive.val =
      .oadd nOmegaFive.val 1 (.oadd nFive.val 1 nFive.val) := by
  decide

/-- Verified `< ε₀` interval check at `ω^(ω⁵)` (true at endpoint, false one step past). -/
theorem r1calc_omegaPow_omegaFive_interval :
    intervalCheck nOmegaPowOmegaFive
      ⟨.oadd nOmegaFive.val 1 (.oadd nFive.val 1 nFive.val), by decide⟩ = true ∧
    intervalCheck nOmegaPowOmegaFive
      ⟨.oadd nOmegaFive.val 1 (.oadd nFive.val 1 nSix.val), by decide⟩ = false := by
  decide

/-- Verified `< ε₀` endpoint: `endpoint (ω^(ω⁶)) = ω^(ω⁶) + ω⁶ + 6`. -/
theorem r1calc_omegaPow_omegaSix_endpoint :
    endpoint nOmegaPowOmegaSix.val =
      .oadd nOmegaSix.val 1 (.oadd nSix.val 1 nSix.val) := by
  decide

/-- Verified `< ε₀` interval check at `ω^(ω⁶)` (true at endpoint, false one step past). -/
theorem r1calc_omegaPow_omegaSix_interval :
    intervalCheck nOmegaPowOmegaSix
      ⟨.oadd nOmegaSix.val 1 (.oadd nSix.val 1 nSix.val), by decide⟩ = true ∧
    intervalCheck nOmegaPowOmegaSix
      ⟨.oadd nOmegaSix.val 1 (.oadd nSix.val 1 nSeven.val), by decide⟩ = false := by
  decide

end R1CalculatorChecks

#print axioms cof_zero_of_proper_rel1
#print axioms proper_rel2_dvd_right
#print axioms firstTop_dvd
#print axioms firstTop_wall
#print axioms finset_rhoCovering_below_chainCut
#print axioms chainCut_rel1_all
#print axioms chainCut_mul_nat_rel1_all
#print axioms not_min1_above_chainCut
#print axioms not_relStops_above_chainCut
#print axioms not_wall_ge_chainCut
#print axioms relStops_upper
#print axioms relInternal_test_global
#print axioms relStops_iff_global
#print axioms chainCut_eq_infOp_internal_test
#print axioms relStops_infOp_imp_le
#print axioms r1calc_omegaPow_omegaFive_endpoint
#print axioms r1calc_omegaPow_omegaFive_interval
#print axioms r1calc_omegaPow_omegaSix_endpoint
#print axioms r1calc_omegaPow_omegaSix_interval

end LogicUnity.CrossRepo.HeightRelChainCutGlobalReach
