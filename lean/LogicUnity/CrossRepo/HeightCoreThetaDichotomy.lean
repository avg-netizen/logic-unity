import LogicUnity.CrossRepo.HeightWitnessSplit
import LogicUnity.CrossRepo.Wilken2021EndExt
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking

/-!
# HEIGHT: Exact Limit `Stops`/`Min1`/`OpenWall` Equivalence and Uniform-in-Level
`coreBound`–`ϑ^{n+1}_0` Collapsing Dichotomy

Advances `ROADMAP.md` active target **HEIGHT** (`coreBound = Wilken2021.oneInf stdΩ`),
complementary to `HeightWitnessSplit` (A-R1451), `HeightThetaSvo` (A-R1477), and
`HeightUniformLevels` (2026-12-17):

1. **Exact limit-ordinal equivalence `Stops ↔ Min1 ↔ OpenWall` in pure `R₂`**
   (unconditional for every `presents (· ≤ 2) false R`):
   * `min1_iff_openWall`: for every ordinal `L`, `Min1 (R 1) L ↔ OpenWall R L`.
   * `stops_iff_min1_of_isSuccLimit`, `stops_iff_openWall_of_isSuccLimit`: for every
     limit ordinal `L`, `Stops R L ↔ Min1 (R 1) L ↔ OpenWall R L`.
   * `internal_test_min1_of_isSuccLimit`, `internal_test_openWall_of_isSuccLimit`:
     sharpens `RoadmapHeight.internal_test` at any limit ordinal `L`.
   * `min1_iSup_of_strictMono`, `openWall_iSup_of_strictMono`: `Min1 (R 1)` and
     `OpenWall R` are closed under strict suprema of strictly increasing `ℕ`-sequences.

2. **Uniform-in-level Wilken tower properties & exact `coreBound`–`ϑ^{n+1}_0` dichotomy**:
   * `thetaSup_strictMono_level`, `thetaSup_lt_oneInf`: `n ↦ thetaSup stdΩ (n + 1) 0`
     is strictly increasing with every level strictly below `oneInf stdΩ` (sharpening
     A-R1477's non-strict `thetaSup stdΩ 2 0 ≤ oneInf stdΩ`).
   * `thetaSup_isPrincipal`, `oneInf_isPrincipal`, `oneInf_isSuccLimit`,
     `coreBound_isPrincipal`, `coreBound_isSuccLimit`: additive principality and limit
     structure across all levels and at `coreBound`.
   * `stops_thetaSup_iff_min1`, `stops_oneInf_iff_min1`,
     `coreBound_eq_oneInf_iff_rich_and_min1`, `min1_oneInf_of_uniform_min1`:
     uniform-in-`n` `Min1`/`Stops` interface on Wilken's tower.
   * `coreBound_lt_thetaSup_iff_exists_theta`,
     `coreBound_lt_thetaSup_iff_existsUnique_theta`,
     `thetaSup_le_coreBound_iff_not_in_theta_range`,
     `oneInf_le_coreBound_iff_not_in_any_theta_range`,
     `coreBound_theta_endext_stable`:
     uniformly for every level `n : ℕ`, `coreBound < thetaSup stdΩ (n + 1) 0` holds iff
     `coreBound = theta stdΩ (n + 1) 0 ξ` for a **unique** `ξ < dom stdΩ (n + 1) 0` in
     `T stdΩ (n + 1) 0`; moreover, such a collapsing index `ξ` is stable under end-extension
     across all higher levels `m ≥ n`, and `oneInf stdΩ ≤ coreBound` holds iff `coreBound`
     lies outside the `T`-range of `theta stdΩ (n + 1) 0` at every level `n`.
   * `not_min1_thetaSup_of_coreBound_lt`, `min1_thetaSup_imp_not_in_theta_range`:
     any level `thetaSup stdΩ (n + 1) 0` strictly above `coreBound` fails `Min1`/`Stops`
     with explicit witness `R 1 coreBound (thetaSup stdΩ (n + 1) 0)`.

3. **Uniform-in-level `R₂` structural exclusions & concrete anchors**:
   * `thetaSup_min1_structure`: for every `n : ℕ`, if `Min1 (R 1) (thetaSup stdΩ (n + 1) 0)`
     (equivalently `Stops R (thetaSup stdΩ (n + 1) 0)`), then `thetaSup stdΩ (n + 1) 0 ≤ coreBound`,
     `R 1 (thetaSup stdΩ (n + 1) 0) (thetaSup stdΩ (n + 1) 0 + 1)`,
     `¬ HardWall R (thetaSup stdΩ (n + 1) 0)`, and `thetaSup stdΩ (n + 1) 0` has no proper
     `<₂`-successor. Same at `oneInf stdΩ` (`oneInf_min1_structure`).
   * `thetaSup_one_anchor`: unconditional level-1 anchor at `thetaSup stdΩ 1 0 = ε_ 0`.
   * `R1Calculator` kernel checks (`by decide`) for concrete `< ε₀` values.
-/

namespace LogicUnity.CrossRepo.HeightCoreThetaDichotomy

open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open Alexander313.Carlson (coreBound coreBound_lt_omega_one)
open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff stops_upper internal_test)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 rows1_closed)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking
  (not_rowTwo_of_min1 rowOne_succ_of_limit_min1)
open LogicUnity.CrossRepo.Wilken2021
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Exact limit-ordinal equivalence `Stops ↔ Min1 ↔ OpenWall` in pure `R₂` -/

section LimitEquivalence

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- Globally in pure `R₂`, `≤₁`-minimality and being an open wall coincide at every ordinal. -/
theorem min1_iff_openWall (L : O) : Min1 (R 1) L ↔ OpenWall R L := by
  constructor
  · intro hmin u hu y hy hr
    exact hmin u hu (rows1_between hR hu.le hy hr)
  · intro hopen u hu hr
    exact hopen u hu L le_rfl hr

/-- `Stops R L` implies `Min1 (R 1) L` at every ordinal `L`. -/
theorem min1_of_stops {L : O} (hS : Stops R L) : Min1 (R 1) L := by
  intro u hu hr
  obtain ⟨y, huy, hyL, hnr⟩ := hS u hu
  exact hnr (rows1_between hR huy.le hyL.le hr)

/-- At any limit ordinal `L`, `Min1 (R 1) L` implies `Stops R L` via right-limit closure of `R 1`. -/
theorem stops_of_min1_of_isSuccLimit {L : O} (hL : Order.IsSuccLimit L) (hmin : Min1 (R 1) L) :
    Stops R L := by
  intro x hx
  by_contra hno
  push Not at hno
  have hreach : R 1 x L := by
    refine rows1_closed hR hx.le ?_
    intro α hα
    have hm : max α x < L := max_lt hα hx
    have hsucc : max α x + 1 < L := by
      simpa [Order.succ_eq_add_one] using hL.succ_lt hm
    refine ⟨max α x + 1, (le_max_left α x).trans_lt (lt_add_one _), hsucc,
      hno _ ((le_max_right α x).trans_lt (lt_add_one _)) hsucc⟩
  exact hmin x hx hreach

/-- **Exact limit-ordinal equivalence:** at every limit ordinal `L` in pure `R₂`,
`Stops R L ↔ Min1 (R 1) L`. -/
theorem stops_iff_min1_of_isSuccLimit {L : O} (hL : Order.IsSuccLimit L) :
    Stops R L ↔ Min1 (R 1) L :=
  ⟨min1_of_stops hR, stops_of_min1_of_isSuccLimit hR hL⟩

/-- **Exact limit-ordinal equivalence:** at every limit ordinal `L` in pure `R₂`,
`Stops R L ↔ OpenWall R L`. -/
theorem stops_iff_openWall_of_isSuccLimit {L : O} (hL : Order.IsSuccLimit L) :
    Stops R L ↔ OpenWall R L :=
  (stops_iff_min1_of_isSuccLimit hR hL).trans (min1_iff_openWall hR L)

/-- Sharpened `RoadmapHeight.internal_test` at any limit ordinal `L`:
`coreBound = L ↔ Rich R L ∧ Min1 (R 1) L`. -/
theorem internal_test_min1_of_isSuccLimit {L : O} (hL : Order.IsSuccLimit L) :
    coreBound = L ↔ Rich R L ∧ Min1 (R 1) L := by
  rw [internal_test hR L, stops_iff_min1_of_isSuccLimit hR hL]

/-- Sharpened `RoadmapHeight.internal_test` at any limit ordinal `L` in `OpenWall` form. -/
theorem internal_test_openWall_of_isSuccLimit {L : O} (hL : Order.IsSuccLimit L) :
    coreBound = L ↔ Rich R L ∧ OpenWall R L := by
  rw [internal_test hR L, stops_iff_openWall_of_isSuccLimit hR hL]

/-- `Min1 (R 1)` is closed under strict suprema of strictly increasing `ℕ`-sequences. -/
theorem min1_iSup_of_strictMono {f : ℕ → O} (hf : StrictMono f)
    (hmin : ∀ n, Min1 (R 1) (f n)) : Min1 (R 1) (⨆ n, f n) := by
  apply min1_of_stops hR
  apply HeightWitnessSplit.stops_of_cofinal_min1
  intro x hx
  obtain ⟨n, hxn⟩ := Ordinal.lt_iSup_iff.1 hx
  exact ⟨f n, hxn, (hf (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup f (n + 1)), hmin n⟩

/-- `OpenWall R` is closed under strict suprema of strictly increasing `ℕ`-sequences. -/
theorem openWall_iSup_of_strictMono {f : ℕ → O} (hf : StrictMono f)
    (hopen : ∀ n, OpenWall R (f n)) : OpenWall R (⨆ n, f n) :=
  (min1_iff_openWall hR _).1 (min1_iSup_of_strictMono hR hf fun n =>
    (min1_iff_openWall hR _).2 (hopen n))

end LimitEquivalence

/-! ### 2. Uniform-in-level Wilken tower properties & `coreBound`–`ϑ^{n+1}_0` dichotomy -/

section UniformTowerDichotomy

/-- `n ↦ thetaSup stdΩ (n + 1) 0` is strictly increasing in the level `n`. -/
theorem thetaSup_strictMono_level : StrictMono fun n : ℕ => thetaSup stdΩ (n + 1) 0 :=
  strictMono_nat_of_lt_succ fun n => thetaSup_lt_succ stdLadder (Nat.succ_pos n)

/-- Every finite Wilken tower level lies strictly below `oneInf stdΩ`
(sharpening A-R1477's non-strict `thetaSup stdΩ 2 0 ≤ oneInf stdΩ`). -/
theorem thetaSup_lt_oneInf (n : ℕ) : thetaSup stdΩ (n + 1) 0 < oneInf stdΩ :=
  (thetaSup_strictMono_level (Nat.lt_succ_self n)).trans_le
    (Ordinal.le_iSup (fun k => thetaSup stdΩ (k + 1) 0) (n + 1))

/-- Every finite Wilken tower level `thetaSup stdΩ (n + 1) 0` is a limit ordinal. -/
theorem thetaSup_std_isSuccLimit (n : ℕ) : Order.IsSuccLimit (thetaSup stdΩ (n + 1) 0) := by
  have h0 : (0 : O) < thetaSup stdΩ (n + 1) 0 :=
    lt_of_le_of_lt zero_le (lt_thetaSup stdLadder (Nat.succ_pos n) 0)
  refine Ordinal.isSuccLimit_iff.2 ⟨h0.ne', ?_⟩
  intro a ha
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 ha.lt
  exact ha.2 hk (lt_thetaSup stdLadder (Nat.succ_pos n) k)

/-- `oneInf stdΩ` is a limit ordinal. -/
theorem oneInf_isSuccLimit : Order.IsSuccLimit (oneInf stdΩ) := by
  refine Ordinal.isSuccLimit_iff.2 ⟨(zero_lt_one.trans one_lt_std_oneInf).ne', ?_⟩
  intro a ha
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 ha.lt
  exact ha.2 hn (thetaSup_lt_oneInf n)

/-- Every finite Wilken tower level `thetaSup stdΩ (n + 1) 0` is additively principal
(via `bigTheta_one_eq` and `theta_principal`). -/
theorem thetaSup_isPrincipal (n : ℕ) : IsPrincipal (· + ·) (thetaSup stdΩ (n + 1) 0) := by
  have hdom : dom stdΩ (n + 1) 0 = bigTheta stdΩ (n + 2) 1 1 :=
    dom_eq_bigTheta stdLadder (Nat.succ_pos n) fun h =>
      bigTheta_one_eq stdLadder 1 h
  rw [← thetaSup_eq_theta_dom stdLadder (Nat.succ_pos n) hdom]
  exact theta_principal (Nat.succ_pos (n + 1)) stdLadder

/-- `oneInf stdΩ` is additively principal. -/
theorem oneInf_isPrincipal : IsPrincipal (· + ·) (oneInf stdΩ) := by
  intro a b ha hb
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 ha
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hb
  let k := max m n
  have ha' : a < thetaSup stdΩ (k + 1) 0 :=
    hm.trans_le (thetaSup_strictMono_level.monotone (le_max_left m n))
  have hb' : b < thetaSup stdΩ (k + 1) 0 :=
    hn.trans_le (thetaSup_strictMono_level.monotone (le_max_right m n))
  exact (thetaSup_isPrincipal k ha' hb').trans (thetaSup_lt_oneInf k)

/-- `coreBound` is additively principal (from `RnUnmarkedCore313.add_lt_coreBound_of_hardWall`). -/
theorem coreBound_isPrincipal : IsPrincipal (· + ·) coreBound := by
  intro a b ha hb
  obtain ⟨H, hHm, haH⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound ha
  exact (add_le_add haH le_rfl).trans_lt
    (RnUnmarkedCore313.add_lt_coreBound_of_hardWall hHm hb)

/-- `coreBound` is a limit ordinal. -/
theorem coreBound_isSuccLimit : Order.IsSuccLimit coreBound := by
  refine Ordinal.isSuccLimit_iff.2 ⟨RnBeyondCore.coreBound_pos.ne', ?_⟩
  intro a ha
  exact ha.2 (lt_add_one a) (RnUnmarkedCore313.add_one_lt_coreBound ha.lt)

/-- **Uniform-in-level `coreBound`–`ϑ^{n+1}_0` collapsing dichotomy (existence form):**
for every level `n : ℕ`, `coreBound < thetaSup stdΩ (n + 1) 0` iff `coreBound` is the
collapse `theta stdΩ (n + 1) 0 ξ` of some `ξ < dom stdΩ (n + 1) 0` in `T stdΩ (n + 1) 0`. -/
theorem coreBound_lt_thetaSup_iff_exists_theta (n : ℕ) :
    coreBound < thetaSup stdΩ (n + 1) 0 ↔
      ∃ ξ < dom stdΩ (n + 1) 0, T stdΩ (n + 1) 0 ξ ∧ theta stdΩ (n + 1) 0 ξ = coreBound := by
  have hpos : 0 < n + 1 := Nat.succ_pos n
  constructor
  · intro hlt
    have hT : T stdΩ (n + 1) 0 coreBound :=
      (T_iff_lt_thetaSup stdLadder hpos coreBound_lt_std_Omega_one).2 hlt
    have hdom : C stdΩ (n + 1) 0 (dom stdΩ (n + 1) 0) 0 coreBound :=
      T_dom stdLadder hpos hT
    rcases Hull.principal_cases hdom coreBound_isPrincipal with
      h1 | h1 | ⟨k, ξ, hk, hkn, _, _, heq⟩ | ⟨ξ, hξdom, hξmem, heq⟩
    · have h1' : coreBound < 1 := by simpa [stdΩ_zero] using h1
      have h1le : (1 : O) ≤ coreBound := by simpa using (natCast_lt_coreBound 1).le
      exact absurd h1' (not_lt.2 h1le)
    · exact absurd h1 (not_lt_zero0 _)
    · have hge : stdΩ 1 ≤ coreBound := by
        rw [heq]
        exact Omega_succ_le_theta_high stdLadder hk hkn ξ
      exact absurd coreBound_lt_std_Omega_one (not_lt.2 hge)
    · exact ⟨ξ, hξdom, hξmem.mono (dom_le stdLadder) le_rfl, heq.symm⟩
  · rintro ⟨ξ, hξdom, hξT, hξeq⟩
    have hT : T stdΩ (n + 1) 0 coreBound := by
      rw [← hξeq]
      exact Hull.self (hξdom.trans_le (dom_le stdLadder)) hξT
    exact (T_iff_lt_thetaSup stdLadder hpos coreBound_lt_std_Omega_one).1 hT

/-- **Uniform-in-level `coreBound`–`ϑ^{n+1}_0` collapsing dichotomy (unique witness):**
when `coreBound < thetaSup stdΩ (n + 1) 0`, the collapsing index `ξ < dom stdΩ (n + 1) 0`
in `T stdΩ (n + 1) 0` with `theta stdΩ (n + 1) 0 ξ = coreBound` is unique. -/
theorem coreBound_lt_thetaSup_iff_existsUnique_theta (n : ℕ) :
    coreBound < thetaSup stdΩ (n + 1) 0 ↔
      ∃! ξ, ξ < dom stdΩ (n + 1) 0 ∧ T stdΩ (n + 1) 0 ξ ∧ theta stdΩ (n + 1) 0 ξ = coreBound := by
  rw [coreBound_lt_thetaSup_iff_exists_theta n]
  constructor
  · rintro ⟨ξ, hξdom, hξT, hξeq⟩
    refine ⟨ξ, ⟨hξdom, hξT, hξeq⟩, ?_⟩
    rintro η ⟨_, _, hηeq⟩
    have hcoll1 : theta stdΩ (n + 1) 0 η < stdΩ 1 := by
      rw [hηeq]; exact coreBound_lt_std_Omega_one
    have hcoll2 : theta stdΩ (n + 1) 0 ξ < stdΩ 1 := by
      rw [hξeq]; exact coreBound_lt_std_Omega_one
    exact theta_injective (Nat.succ_pos n) hcoll1 hcoll2 (hηeq.trans hξeq.symm)
  · rintro ⟨ξ, hξ, _⟩
    exact ⟨ξ, hξ⟩

/-- **Uniform-in-level lower-bound criterion:** `thetaSup stdΩ (n + 1) 0 ≤ coreBound` iff
`coreBound` is never hit by `theta stdΩ (n + 1) 0` on `T stdΩ (n + 1) 0 ∩ dom stdΩ (n + 1) 0`. -/
theorem thetaSup_le_coreBound_iff_not_in_theta_range (n : ℕ) :
    thetaSup stdΩ (n + 1) 0 ≤ coreBound ↔
      ∀ ξ < dom stdΩ (n + 1) 0, T stdΩ (n + 1) 0 ξ → theta stdΩ (n + 1) 0 ξ ≠ coreBound := by
  rw [← not_lt, coreBound_lt_thetaSup_iff_exists_theta n]
  push Not
  rfl

/-- **Global `oneInf stdΩ ≤ coreBound` criterion:** `oneInf stdΩ ≤ coreBound` iff
`coreBound` is never hit by `theta stdΩ (n + 1) 0` on `T stdΩ (n + 1) 0 ∩ dom stdΩ (n + 1) 0`
at any finite level `n : ℕ`. -/
theorem oneInf_le_coreBound_iff_not_in_any_theta_range :
    oneInf stdΩ ≤ coreBound ↔
      ∀ n : ℕ, ∀ ξ < dom stdΩ (n + 1) 0, T stdΩ (n + 1) 0 ξ → theta stdΩ (n + 1) 0 ξ ≠ coreBound := by
  constructor
  · intro hle n
    exact (thetaSup_le_coreBound_iff_not_in_theta_range n).1
      ((thetaSup_lt_oneInf n).le.trans hle)
  · intro h
    exact Ordinal.iSup_le fun n => (thetaSup_le_coreBound_iff_not_in_theta_range n).2 (h n)

/-- **End-extension stability of a collapsing index for `coreBound`:**
if `coreBound = theta stdΩ (n + 1) 0 ξ` with `ξ < dom stdΩ (n + 1) 0` and `T stdΩ (n + 1) 0 ξ`,
then for every higher level `m ≥ n`, the same `ξ` satisfies `ξ < dom stdΩ (m + 1) 0`,
`T stdΩ (m + 1) 0 ξ`, and `theta stdΩ (m + 1) 0 ξ = coreBound`. -/
theorem coreBound_theta_endext_stable {n m : ℕ} (hnm : n ≤ m) {ξ : O}
    (hξdom : ξ < dom stdΩ (n + 1) 0) (hξT : T stdΩ (n + 1) 0 ξ)
    (hξeq : theta stdΩ (n + 1) 0 ξ = coreBound) :
    ξ < dom stdΩ (m + 1) 0 ∧ T stdΩ (m + 1) 0 ξ ∧ theta stdΩ (m + 1) 0 ξ = coreBound := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨hξdom, hξT, hξeq⟩
  | succ k hnk ih =>
    rcases ih with ⟨hdom_k, hT_k, heq_k⟩
    have hT_succ : T stdΩ (k + 2) 0 ξ := T_subset stdLadder (Nat.succ_pos k) hT_k
    have hξlt : ξ < stdΩ 2 := hdom_k.trans_le (dom_le stdLadder)
    have hdom_succ : ξ < dom stdΩ (k + 2) 0 :=
      lt_dom stdLadder le_rfl (Nat.succ_pos (k + 1)) zero_le hT_succ hξlt
    have heq_succ : theta stdΩ (k + 2) 0 ξ = coreBound := by
      rw [← theta_endext stdLadder (Nat.succ_pos k) hdom_k, heq_k]
    exact ⟨hdom_succ, hT_succ, heq_succ⟩

end UniformTowerDichotomy

/-! ### 3. Uniform-in-level pure-`R₂` interface and structural exclusions -/

section UniformR2Interface

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- Uniformly for every `n : ℕ`, `Stops` and `Min1` coincide at `thetaSup stdΩ (n + 1) 0`. -/
theorem stops_thetaSup_iff_min1 (n : ℕ) :
    Stops R (thetaSup stdΩ (n + 1) 0) ↔ Min1 (R 1) (thetaSup stdΩ (n + 1) 0) :=
  stops_iff_min1_of_isSuccLimit hR (thetaSup_std_isSuccLimit n)

/-- `Stops` and `Min1` coincide at `oneInf stdΩ`. -/
theorem stops_oneInf_iff_min1 :
    Stops R (oneInf stdΩ) ↔ Min1 (R 1) (oneInf stdΩ) :=
  stops_iff_min1_of_isSuccLimit hR oneInf_isSuccLimit

/-- Exact `Min1` reformulation of `RoadmapHeight.internal_test` for `HEIGHT`:
`coreBound = oneInf stdΩ ↔ Rich R (oneInf stdΩ) ∧ Min1 (R 1) (oneInf stdΩ)`. -/
theorem coreBound_eq_oneInf_iff_rich_and_min1 :
    coreBound = oneInf stdΩ ↔ Rich R (oneInf stdΩ) ∧ Min1 (R 1) (oneInf stdΩ) :=
  internal_test_min1_of_isSuccLimit hR oneInf_isSuccLimit

/-- Uniform `Min1` at every finite level `thetaSup stdΩ (n + 1) 0` implies `Min1` at `oneInf stdΩ`
and `oneInf stdΩ ≤ coreBound`. -/
theorem min1_oneInf_of_uniform_min1 (h : ∀ n : ℕ, Min1 (R 1) (thetaSup stdΩ (n + 1) 0)) :
    Min1 (R 1) (oneInf stdΩ) ∧ oneInf stdΩ ≤ coreBound := by
  have hmin : Min1 (R 1) (oneInf stdΩ) := min1_iSup_of_strictMono hR thetaSup_strictMono_level h
  exact ⟨hmin, (RnBeyondCore.coreBound_isGreatest_min1 hR).2 hmin⟩

/-- Any Wilken level strictly above `coreBound` fails `Min1` (and `Stops`), witnessed explicitly
by `R 1 coreBound (thetaSup stdΩ (n + 1) 0)`. -/
theorem not_min1_thetaSup_of_coreBound_lt {n : ℕ} (hlt : coreBound < thetaSup stdΩ (n + 1) 0) :
    R 1 coreBound (thetaSup stdΩ (n + 1) 0) ∧ ¬ Min1 (R 1) (thetaSup stdΩ (n + 1) 0) := by
  have hr : R 1 coreBound (thetaSup stdΩ (n + 1) 0) :=
    RnBeyondCore.coreBound_rowOne_all hR hlt.le
  exact ⟨hr, fun hmin => hmin coreBound hlt hr⟩

/-- Any `≤₁`-minimal Wilken level `thetaSup stdΩ (n + 1) 0` excludes `coreBound` from the
`T`-range of `theta stdΩ (n + 1) 0`. -/
theorem min1_thetaSup_imp_not_in_theta_range {n : ℕ}
    (hmin : Min1 (R 1) (thetaSup stdΩ (n + 1) 0)) :
    ∀ ξ < dom stdΩ (n + 1) 0, T stdΩ (n + 1) 0 ξ → theta stdΩ (n + 1) 0 ξ ≠ coreBound :=
  (thetaSup_le_coreBound_iff_not_in_theta_range n).1
    ((RnBeyondCore.coreBound_isGreatest_min1 hR).2 hmin)

/-- **Uniform-in-level pure-`R₂` structure at any `≤₁`-minimal `thetaSup stdΩ (n + 1) 0`:**
whenever `Min1 (R 1) (thetaSup stdΩ (n + 1) 0)` holds, `thetaSup stdΩ (n + 1) 0`:
(a) is `≤ coreBound`, (b) satisfies `R 1 L (L + 1)`, (c) is NOT a hard wall, and
(d) has no proper `<₂`-successor. -/
theorem thetaSup_min1_structure {n : ℕ} (hmin : Min1 (R 1) (thetaSup stdΩ (n + 1) 0)) :
    thetaSup stdΩ (n + 1) 0 ≤ coreBound ∧
    R 1 (thetaSup stdΩ (n + 1) 0) (thetaSup stdΩ (n + 1) 0 + 1) ∧
    ¬ HardWall R (thetaSup stdΩ (n + 1) 0) ∧
    ∀ y > thetaSup stdΩ (n + 1) 0, ¬ R 2 (thetaSup stdΩ (n + 1) 0) y := by
  have hle : thetaSup stdΩ (n + 1) 0 ≤ coreBound :=
    (RnBeyondCore.coreBound_isGreatest_min1 hR).2 hmin
  have hsucc : R 1 (thetaSup stdΩ (n + 1) 0) (thetaSup stdΩ (n + 1) 0 + 1) :=
    rowOne_succ_of_limit_min1 hR (thetaSup_std_isSuccLimit n) hmin
  have hnhw : ¬ HardWall R (thetaSup stdΩ (n + 1) 0) :=
    fun hw => hw _ le_rfl _ (lt_add_one _) hsucc
  have hnr2 : ∀ y > thetaSup stdΩ (n + 1) 0, ¬ R 2 (thetaSup stdΩ (n + 1) 0) y :=
    fun y hy => not_rowTwo_of_min1 hR (by decide) (by decide) hmin hy
  exact ⟨hle, hsucc, hnhw, hnr2⟩

/-- Same structural package at `oneInf stdΩ` under `Min1 (R 1) (oneInf stdΩ)`. -/
theorem oneInf_min1_structure (hmin : Min1 (R 1) (oneInf stdΩ)) :
    oneInf stdΩ ≤ coreBound ∧
    R 1 (oneInf stdΩ) (oneInf stdΩ + 1) ∧
    ¬ HardWall R (oneInf stdΩ) ∧
    ∀ y > oneInf stdΩ, ¬ R 2 (oneInf stdΩ) y := by
  have hle : oneInf stdΩ ≤ coreBound :=
    (RnBeyondCore.coreBound_isGreatest_min1 hR).2 hmin
  have hsucc : R 1 (oneInf stdΩ) (oneInf stdΩ + 1) :=
    rowOne_succ_of_limit_min1 hR oneInf_isSuccLimit hmin
  have hnhw : ¬ HardWall R (oneInf stdΩ) :=
    fun hw => hw _ le_rfl _ (lt_add_one _) hsucc
  have hnr2 : ∀ y > oneInf stdΩ, ¬ R 2 (oneInf stdΩ) y :=
    fun y hy => not_rowTwo_of_min1 hR (by decide) (by decide) hmin hy
  exact ⟨hle, hsucc, hnhw, hnr2⟩

/-- **Unconditional level-1 concrete anchor** at `thetaSup stdΩ 1 0 = ε_ 0`. -/
theorem thetaSup_one_anchor :
    thetaSup stdΩ 1 0 = ε_ (0 : O) ∧
    Min1 (R 1) (thetaSup stdΩ 1 0) ∧
    Stops R (thetaSup stdΩ 1 0) ∧
    R 1 (thetaSup stdΩ 1 0) (thetaSup stdΩ 1 0 + 1) ∧
    ¬ HardWall R (thetaSup stdΩ 1 0) ∧
    thetaSup stdΩ 1 0 < coreBound ∧
    thetaSup stdΩ 1 0 < oneInf stdΩ := by
  have heq : thetaSup stdΩ 1 0 = ε_ (0 : O) := HeightWitnessSplit.thetaSup_std_one_zero_eq_eps0
  have hmin : Min1 (R 1) (thetaSup stdΩ 1 0) := by
    rw [heq]
    exact (min1_iff_openWall hR _).2 (RnTopPointUnconditional.openWall_e hR)
  have hst : Stops R (thetaSup stdΩ 1 0) := (stops_thetaSup_iff_min1 hR 0).2 hmin
  have hstr := thetaSup_min1_structure hR hmin
  exact ⟨heq, hmin, hst, hstr.2.1, hstr.2.2.1,
    HeightWitnessSplit.thetaSup_std_one_zero_lt_coreBound hR, thetaSup_lt_oneInf 0⟩

end UniformR2Interface

/-! ### 4. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaMul2 : NONote := ⟨.oadd nOne.val 2 .zero, by decide⟩
private def nOmegaCube : NONote := ⟨.oadd nThree.val 1 .zero, by decide⟩
private def nOmegaPowOmegaMul2 : NONote := ⟨.oadd nOmegaMul2.val 1 .zero, by decide⟩

/-- `lh(ω³) = ω³ + 3` (`endpoint` check below `ε₀`). -/
theorem r1calc_endpoint_omega_cube :
    endpoint nOmegaCube.val = .oadd nThree.val 1 nThree.val := by decide

theorem r1calc_interval_omega_cube :
    intervalCheck nOmegaCube ⟨.oadd nThree.val 1 nThree.val, by decide⟩ = true := by decide

/-- `lh(ω^(ω·2)) = ω^(ω·2) + ω·2 + 1` (`endpoint` check below `ε₀`). -/
theorem r1calc_endpoint_omega_pow_omega_mul2 :
    endpoint nOmegaPowOmegaMul2.val =
      .oadd nOmegaMul2.val 1 (.oadd nOne.val 2 nOne.val) := by decide

theorem r1calc_interval_omega_pow_omega_mul2 :
    intervalCheck nOmegaPowOmegaMul2
      ⟨.oadd nOmegaMul2.val 1 (.oadd nOne.val 2 nOne.val), by decide⟩ = true := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightCoreThetaDichotomy

#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.min1_iff_openWall
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.stops_iff_min1_of_isSuccLimit
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.stops_iff_openWall_of_isSuccLimit
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.internal_test_min1_of_isSuccLimit
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.min1_iSup_of_strictMono
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.openWall_iSup_of_strictMono
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.thetaSup_strictMono_level
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.thetaSup_lt_oneInf
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.thetaSup_std_isSuccLimit
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.oneInf_isSuccLimit
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.thetaSup_isPrincipal
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.oneInf_isPrincipal
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.coreBound_isPrincipal
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.coreBound_isSuccLimit
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.coreBound_lt_thetaSup_iff_exists_theta
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.coreBound_lt_thetaSup_iff_existsUnique_theta
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.thetaSup_le_coreBound_iff_not_in_theta_range
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.oneInf_le_coreBound_iff_not_in_any_theta_range
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.coreBound_theta_endext_stable
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.stops_thetaSup_iff_min1
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.stops_oneInf_iff_min1
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.coreBound_eq_oneInf_iff_rich_and_min1
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.min1_oneInf_of_uniform_min1
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.not_min1_thetaSup_of_coreBound_lt
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.min1_thetaSup_imp_not_in_theta_range
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.thetaSup_min1_structure
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.oneInf_min1_structure
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.thetaSup_one_anchor
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.r1calc_endpoint_omega_cube
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.r1calc_interval_omega_cube
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.r1calc_endpoint_omega_pow_omega_mul2
#print axioms LogicUnity.CrossRepo.HeightCoreThetaDichotomy.r1calc_interval_omega_pow_omega_mul2
