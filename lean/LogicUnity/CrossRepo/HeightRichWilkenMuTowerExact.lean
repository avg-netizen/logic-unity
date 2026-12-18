import LogicUnity.CrossRepo.DotWilkenHeightMaxMuTower
import LogicUnity.CrossRepo.HeightRichTowerBands
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy
import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import R1Calculator

/-!
# HEIGHT (`Rich`): Exact Wilken `muBase` Characterization of `towerID (n + 1)` and `BHO = towerID 1` Matching `NativeMuFirstLevelFinal`

Advances `ROADMAP.md` Queue 1 (**HEIGHT**, `C = W`, `Rich` direction) by establishing the exact
Wilken-side counterpart of `NativeMuFirstLevelFinal` (A-R1578):

1. **Exact first-level relative collapse `thetaSup (baseΩ a) 1 0 = nextEps a` and exact
   evaluation of `muBase 1` along Wilken's tower (`towerID n = thetaSup stdΩ (n + 1) 0`):**
   - `thetaSup_baseΩ_one_eq_nextEps`, `nest_baseΩ_one_eq_nextEps`: for every epsilon number `a`,
     `thetaSup (baseΩ a) 1 0 = nest (baseΩ a) 1 0 = nextEps a`.
   - `muBase_one_towerID_zero`: `muBase 1 (towerID 0) = ω` (at `towerID 0 = ε₀`).
   - `muBase_one_towerID_succ`: `muBase 1 (towerID (n + 1)) = thetaSup (baseΩ (towerID (n + 1))) (n + 1) 0`
     for every `n : ℕ`.
   - `muBase_one_towerID_one`: `muBase 1 (towerID 1) = nextEps (towerID 1)` (at `towerID 1 = BHO`).
   - `nextEps_lt_muBase_towerID_succ_succ`: for every `n : ℕ`,
     `nextEps (towerID (n + 2)) < muBase 1 (towerID (n + 2)) < alphaPlus stdΩ (towerID (n + 2))`.

2. **Uniform-in-`n` strict bound below `towerID (n + 1)` and exact `IsLeast` characterization
   of Wilken's entire tower:**
   - `arg0_lt_nest_of_lt_towerID`: for every epsilon `α < towerID n`, `arg0 stdΩ α < nest stdΩ (n + 1) 1`.
   - `muBase_one_lt_thetaSup_of_lt_towerID_succ`: for every `n : ℕ` and epsilon `α < towerID (n + 1)`,
     `muBase 1 α < thetaSup (baseΩ α) (n + 1) 0`.
   - `muBase_one_lt_nextEps_of_lt_towerID_one`: for every epsilon `α < towerID 1`,
     `muBase 1 α < nextEps α`.
   - **`towerID_succ_isLeast_muBase`** (uniform in `n : ℕ`):
     `IsLeast {α : O | α < oneInf stdΩ ∧ (ω : O) ^ α = α ∧ thetaSup (baseΩ α) (n + 1) 0 ≤ muBase 1 α} (towerID (n + 1))`.
   - **`towerID_one_isLeast_muBase_nextEps`** (`n = 0`, exact Wilken-side match of
     `NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu`):
     `IsLeast {α : O | α < oneInf stdΩ ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muBase 1 α} (towerID 1)`.

3. **Direct `HEIGHT (Rich)` and `Stops` bridge corollaries with `NativeMuFirstLevelFinal`:**
   - `chainValue_three_lt_thetaSup_three_of_muBase_le_muVal_at_BHO`: if `towerID 1 < A` and
     `muBase 1 (towerID 1) ≤ muVal R (towerID 1)`, then `nativeChainIndex 1 ≤ towerID 1` and
     `chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) < thetaSup stdΩ 3 0`.
   - `towerID_one_le_nativeChainIndex_one_of_muVal_le_muBase`: if `muVal R α ≤ muBase 1 α`
     on all epsilon `α < towerID 1` below `A`, then `towerID 1 ≤ nativeChainIndex 1 < A`,
     `kappaVal R (towerID 1) = towerID 1`, `Min1 (R 1) (towerID 1)`, `OpenWall R (towerID 1)`,
     `Stops R (towerID 1)`, and `towerID 1 < coreBound`.
   - `nativeChainIndex_one_eq_towerID_one_of_mu_match`: combining both identifies
     `nativeChainIndex 1 = towerID 1 = BHO`, `muVal R (towerID 1) = nextEps (towerID 1)`,
     `Stops R (towerID 1)`, and `chainValue 3 = nextEps (towerID 1) * (ω + 1) < thetaSup stdΩ 3 0`.

4. **`R1Calculator` kernel checks (`by decide`) below `ε₀`.**
-/

namespace LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact

open Classical Ordinal OriginalProblems.Patterns
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A)
open LogicUnity.CrossRepo.DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A
  towerID_eq_thetaSup towerID_lt_W terminalCap)
open LogicUnity.CrossRepo.DotWilkenHeightTowerDescent (nest_epsilon_generic chi_nest_zero
  iota_nest_shift_rel mu_nest_descends mu_std_tower_descends)
open LogicUnity.CrossRepo.HeightTowerLocChains (isEps_thetaSup thetaSup_eq_thetaLim_nest
  thetaSup_lt_oneInf nest_lt_thetaLimSup)
open LogicUnity.CrossRepo.HeightRichTowerBands (alphaPlus_towerID_lt_succ)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps
  nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy (min1_iff_openWall
  stops_iff_min1_of_isSuccLimit thetaSup_std_isSuccLimit)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal lhVal kappaVal_spec kappaVal_lt_coreBound
  kappaVal_limit kappaVal_le_lhVal)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal muVal_exists_opow)
open LogicUnity.CrossRepo.DotWilkenHeight (initial_terminal_caps_envelope)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.NativeMuFirstLevel
open scoped Ordinal

/-! ### 1. Exact first-level relative collapse `thetaSup (baseΩ a) 1 0 = nextEps a` and `muBase 1` on Wilken's tower -/

section FirstLevelAndTowerEval

/-- For any epsilon number `a`, the level-1 Wilken supremum over `baseΩ a` is `nextEps a`. -/
theorem thetaSup_baseΩ_one_eq_nextEps {a : O} (ha : IsEps a) :
    thetaSup (baseΩ a) 1 0 = nextEps a := by
  let L := baseLadder (.inr ha : IsE1 a)
  have hnest : thetaSup (baseΩ a) 1 0 = nest (baseΩ a) 1 0 :=
    thetaSup_eq_nest L (Nat.zero_lt_succ 0)
  have hne_ge : nextEps a ≤ thetaSup (baseΩ a) 1 0 := by
    rw [hnest]
    have hgen := nest_epsilon_generic L (Nat.zero_lt_succ 0)
    have hgt : a < nest (baseΩ a) 1 0 := by simpa only [baseΩ_zero] using hgen.2
    exact nextEps_le_of_lt_eps hgt hgen.1
  have hne_lt_Ω1 : nextEps a < baseΩ a 1 :=
    hne_ge.trans_lt (thetaSup_lt L (Nat.zero_lt_succ 0))
  have hbig : ∀ k : ℕ, bigTheta (baseΩ a) 1 k 0 < nextEps a := by
    intro k
    induction k with
    | zero =>
      rw [bigTheta.eq_1]
      simpa using nextEps_pos a
    | succ k ih =>
      have hstep : bigTheta (baseΩ a) 1 (k + 1) 0 =
          theta (baseΩ a) 1 0 (bigTheta (baseΩ a) 1 k 0) := by
        simp [bigTheta.eq_1, Function.iterate_succ_apply']
      rw [hstep]
      have hξΩ : bigTheta (baseΩ a) 1 k 0 < baseΩ a 1 := ih.trans hne_lt_Ω1
      have hle : theta (baseΩ a) 1 0 (bigTheta (baseΩ a) 1 k 0) ≤
          ω ^ (a + bigTheta (baseΩ a) 1 k 0 + 1) := by
        simpa only [baseΩ_zero] using theta_le_opow (Nat.zero_lt_succ 0) L hξΩ
      have hP := eps_principal (nextEps_isEps a)
      have hlim := eps_limit (nextEps_isEps a) (nextEps_pos a)
      have harg : a + bigTheta (baseΩ a) 1 k 0 + 1 < nextEps a :=
        hlim.add_one_lt (hP.1 (lt_nextEps a) ih)
      exact hle.trans_lt (opow_lt_eps (nextEps_isEps a) harg)
  exact le_antisymm (Ordinal.iSup_le fun k => (hbig k).le) hne_ge

/-- Equivalently, `nest (baseΩ a) 1 0 = nextEps a` for every epsilon number `a`. -/
theorem nest_baseΩ_one_eq_nextEps {a : O} (ha : IsEps a) :
    nest (baseΩ a) 1 0 = nextEps a := by
  have L := baseLadder (.inr ha : IsE1 a)
  rw [← thetaSup_eq_nest L (Nat.zero_lt_succ 0)]
  exact thetaSup_baseΩ_one_eq_nextEps ha

/-- At `towerID 0 = ε₀`, Wilken's `muBase 1` evaluates to `ω`. -/
theorem muBase_one_towerID_zero : muBase 1 (towerID 0) = ω := by
  have heps : IsEps (towerID 0) := by
    rw [towerID_eq_thetaSup]; exact isEps_thetaSup 0
  have h0 : towerID 0 = thetaLim stdΩ 0 (nest stdΩ 1 1) := by
    rw [towerID_eq_thetaSup, thetaSup_eq_thetaLim_nest 0]
  have hnest11 : nest stdΩ 1 1 = stdΩ 1 := by
    rw [nest, if_neg (lt_irrefl _)]
    exact thetaLim_zero stdLadder 1
  have hA0 : arg0 stdΩ (towerID 0) = stdΩ 1 := by
    rw [h0, hnest11]
    exact arg0_thetaLim stdLadder (Omega_lt_thetaLimSup stdLadder 0)
  have hAD : argD stdΩ (towerID 0) = stdΩ 1 := by
    unfold argD
    rw [hA0]
    simpa only [add_zero] using
      ((lvl_split stdLadder (dvd_refl (stdΩ 1)) (stdLadder.pos 1)).1 :
        lvl stdΩ 0 (stdΩ 1 + 0) = stdΩ 1)
  have hM := baseLadder (.inr heps : IsE1 (towerID 0))
  have hhi : baseΩ (towerID 0) 0 < oneInf stdΩ := by
    simpa only [baseΩ_zero] using towerID_lt_W 0
  have hiota0 : iotaT stdΩ (baseΩ (towerID 0)) 0 = 0 :=
    iotaT_eq stdLadder hM hhi (IT.zero hM)
  have hchi0 : chi (baseΩ (towerID 0)) 0 = 0 := chi_of_lt hM.zero_pos
  have hEq : argD stdΩ (towerID 0) = stdΩ 1 * ((0 : O) + ((1 : ℕ) : O)) := by
    rw [hAD, zero_add, Nat.cast_one, mul_one]
  unfold muBase
  rw [baseΩ_one, muOp_eq stdLadder (dvd_zero ω) hEq, hiota0, hchi0]
  simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_one, opow_one]

/-- At every positive tower level `towerID (n + 1) = thetaSup stdΩ (n + 2) 0`,
Wilken's `muBase 1` descends by one collapse level to `thetaSup (baseΩ (towerID (n + 1))) (n + 1) 0`. -/
theorem muBase_one_towerID_succ (n : ℕ) :
    muBase 1 (towerID (n + 1)) = thetaSup (baseΩ (towerID (n + 1))) (n + 1) 0 := by
  have heps : IsEps (towerID (n + 1)) := by
    rw [towerID_eq_thetaSup]; exact isEps_thetaSup (n + 1)
  have hM := baseLadder (.inr heps : IsE1 (towerID (n + 1)))
  unfold muBase
  rw [baseΩ_one, thetaSup_eq_nest hM (Nat.succ_pos n), towerID_eq_thetaSup]
  exact mu_std_tower_descends (n + 1) (Nat.succ_pos n)

/-- At `towerID 1 = BHO = thetaSup stdΩ 2 0`, Wilken's `muBase 1` equals `nextEps (towerID 1)`. -/
theorem muBase_one_towerID_one : muBase 1 (towerID 1) = nextEps (towerID 1) := by
  rw [muBase_one_towerID_succ 0]
  have heps : IsEps (towerID 1) := by
    rw [towerID_eq_thetaSup]; exact isEps_thetaSup 1
  exact thetaSup_baseΩ_one_eq_nextEps heps

/-- At `towerID (n + 2)` (`n : ℕ`), `muBase 1` strictly exceeds `nextEps (towerID (n + 2))`
while staying strictly inside the `alphaPlus` band. -/
theorem nextEps_lt_muBase_towerID_succ_succ (n : ℕ) :
    nextEps (towerID (n + 2)) < muBase 1 (towerID (n + 2)) ∧
    muBase 1 (towerID (n + 2)) < alphaPlus stdΩ (towerID (n + 2)) := by
  have heps : IsEps (towerID (n + 2)) := by
    rw [towerID_eq_thetaSup]; exact isEps_thetaSup (n + 2)
  have hM := baseLadder (.inr heps : IsE1 (towerID (n + 2)))
  constructor
  · rw [← thetaSup_baseΩ_one_eq_nextEps heps, muBase_one_towerID_succ (n + 1)]
    have hstep : StrictMono fun k : ℕ => thetaSup (baseΩ (towerID (n + 2))) (k + 1) 0 :=
      strictMono_nat_of_lt_succ fun k => thetaSup_lt_succ hM (Nat.succ_pos k)
    exact hstep (Nat.zero_lt_succ n)
  · have h1 : (1 : O) < towerID (n + 2) := one_lt_of_eps heps
    have hlt : towerID (n + 2) < infOp 1 := infOp_one.symm ▸ towerID_lt_W (n + 2)
    have hb := (evalMuBounds (.inl rfl) heps h1 hlt).1
    simpa only [baseΩ_one] using hb

end FirstLevelAndTowerEval

/-! ### 2. Uniform-in-`n` strict bound below `towerID (n + 1)` and exact `IsLeast` characterization -/

section UniformIsLeastTower

/-- Monotonicity of `Sub` from level `1` down to level `0`. -/
private theorem sub_zero_of_sub_one {γ x : O} (h : Sub stdΩ 1 γ x) : Sub stdΩ 0 γ x := by
  induction h with
  | refl => exact Sub.refl
  | summand h1 h2 _ ih => exact Sub.summand h1 h2 ih
  | app hk hlt _ ih => exact Sub.app (Nat.zero_le _) hlt ih

/-- For any epsilon number `α < towerID n`, its `thetaLim` argument satisfies
`arg0 stdΩ α < nest stdΩ (n + 1) 1`. -/
theorem arg0_lt_nest_of_lt_towerID {n : ℕ} {α : O} (hα : IsEps α) (hlt : α < towerID n) :
    arg0 stdΩ α < nest stdΩ (n + 1) 1 := by
  have hW : α < oneInf stdΩ := hlt.trans (towerID_lt_W n)
  have hT : IsTheta0 stdΩ α :=
    ⟨(TLim_zero_iff_lt_oneInf stdLadder (hW.trans (oneInf_lt stdLadder))).2 hW,
      principal_of_eps hα,
      stdΩ_zero ▸ (one_lt_of_eps hα).le,
      hW.trans (oneInf_lt stdLadder)⟩
  obtain ⟨harg_lt, _, harg_eq⟩ := hT.spec stdLadder
  have hnest_lt : nest stdΩ (n + 1) 1 < thetaLimSup stdΩ 1 := nest_lt_thetaLimSup (by omega)
  have hlt' : thetaLim stdΩ 0 (arg0 stdΩ α) < thetaLim stdΩ 0 (nest stdΩ (n + 1) 1) := by
    rw [harg_eq, ← thetaSup_eq_thetaLim_nest n, ← towerID_eq_thetaSup]
    exact hlt
  rcases (thetaLim_lt_thetaLim_iff stdLadder harg_lt hnest_lt).1 hlt' with ⟨h1, _⟩ | h2
  · exact h1
  · exfalso
    have hT_nest : TLim stdΩ 1 (nest stdΩ (n + 1) 1) :=
      TLim_mono stdLadder
        (by simpa [HeightTowerLocChains.arg0_thetaSup] using
          ((HeightTowerLocChains.thetaSup_isTheta0 n).spec stdLadder).2.1) 1 (by decide)
    have hstar0 : starLim stdΩ 0 (nest stdΩ (n + 1) 1) = 0 := by
      rcases starLim_mem stdLadder hT_nest with hz | hmem
      · exact hz
      · exfalso
        have hpos : (0 : O) < starLim stdΩ 0 (nest stdΩ (n + 1) 1) :=
          (stdLadder.pos 0).trans_le hmem.2.2.1
        exact HeightTowerLocChains.not_sub_nest_of_lt_Omega_one
          (n := n + 1) (m := 1) le_rfl (Nat.succ_le_succ (Nat.zero_le n))
          hpos hmem.2.2.2 (sub_zero_of_sub_one hmem.1)
    rw [harg_eq, hstar0] at h2
    exact (zero_lt_one.trans (one_lt_of_eps hα)).not_ge h2

/-- Helper: `TRestr stdΩ α (limPart (argD stdΩ α / stdΩ 1))` for any epsilon `α < oneInf stdΩ`. -/
private theorem limPart_div_mem_TRestr {α : O} (hα : IsEps α) (hW : α < oneInf stdΩ) :
    TRestr stdΩ α (limPart (argD stdΩ α / stdΩ 1)) := by
  have hT : IsTheta0 stdΩ α :=
    ⟨(TLim_zero_iff_lt_oneInf stdLadder (hW.trans (oneInf_lt stdLadder))).2 hW,
      principal_of_eps hα,
      stdΩ_zero ▸ (one_lt_of_eps hα).le,
      hW.trans (oneInf_lt stdLadder)⟩
  have hM := baseLadder (.inr hα : IsE1 α)
  have hhi : baseΩ α 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hW
  have hlo : stdΩ 0 ≤ baseΩ α 0 := by
    rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps hα).le
  obtain ⟨_, _, u⟩ := IT.total stdLadder hM hhi hlo (argD_mem_TRestr stdLadder hT)
  have hα' : (ω : O) ^ baseΩ α 0 = baseΩ α 0 := by
    rw [baseΩ_zero]; exact hα
  obtain ⟨_, q, _, v, hq, _⟩ := IT.divideOmega stdLadder hM hhi hlo hα' u (lvl_dvd 0 _)
  have hqeq : argD stdΩ α / stdΩ 1 = q := by
    simp only [baseΩ_zero] at hq
    rw [hq, Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']
  obtain ⟨k, hk⟩ := exists_lim_nat q
  have htr : TRestr stdΩ (baseΩ α 0) (limPart q + (k : ℕ)) := by
    rw [← hk]; exact v.tsub stdLadder hM hhi
  have hss : ∀ e, Summand e (limPart q) → Summand e (limPart q + (k : ℕ)) :=
    fun e he => summand_add_left he
      ((natCast_lt_omega0 k).trans_le (by
        simpa only [opow_one] using
          opow_le_opow_right (a := ω) omega0_pos (show 1 ≤ e + 1 from le_add_self)))
  have hres : TRestr stdΩ (baseΩ α 0) (limPart q) :=
    ⟨TLim_of_summands_subset stdLadder htr.1 hss,
      (starLim_le_of_summands stdLadder (TLim_mono stdLadder htr.1 1 (by decide)) hss).trans_lt
        htr.2⟩
  simpa only [baseΩ_zero, hqeq] using hres

/-- **Uniform-in-`n` strict bound below `towerID (n + 1)`:** for every `n : ℕ` and every
epsilon number `α < towerID (n + 1)`, Wilken's `muBase 1 α` stays strictly below
`thetaSup (baseΩ α) (n + 1) 0`. -/
theorem muBase_one_lt_thetaSup_of_lt_towerID_succ (n : ℕ) {α : O}
    (hα : IsEps α) (hlt : α < towerID (n + 1)) :
    muBase 1 α < thetaSup (baseΩ α) (n + 1) 0 := by
  have hW : α < oneInf stdΩ := hlt.trans (towerID_lt_W (n + 1))
  have hM := baseLadder (.inr hα : IsE1 α)
  have hhi : baseΩ α 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hW
  have hlo : stdΩ 0 ≤ baseΩ α 0 := by
    rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps hα).le
  have harg_lt : arg0 stdΩ α < nest stdΩ (n + 2) 1 := arg0_lt_nest_of_lt_towerID hα hlt
  set q := argD stdΩ α / stdΩ 1
  have hargD_le : argD stdΩ α ≤ arg0 stdΩ α := by
    unfold argD
    exact le_self_add.trans_eq (lvl_add_mod0 (Ω := stdΩ) (arg0 stdΩ α))
  have hq_le : q ≤ argD stdΩ α := by
    have h1 : (1 : O) ≤ stdΩ 1 := Order.one_le_iff_pos.2 (stdLadder.pos 1)
    calc q = 1 * q := (one_mul q).symm
      _ ≤ stdΩ 1 * q := mul_le_mul_left h1 q
      _ ≤ stdΩ 1 * q + argD stdΩ α % stdΩ 1 := le_self_add
      _ = argD stdΩ α := Ordinal.div_add_mod (argD stdΩ α) (stdΩ 1)
  have hlim_le : limPart q ≤ q := by
    obtain ⟨k, hk⟩ := exists_lim_nat q
    exact le_self_add.trans_eq hk.symm
  have hlim_lt : limPart q < nest stdΩ (n + 2) 1 :=
    (hlim_le.trans (hq_le.trans hargD_le)).trans_lt harg_lt
  obtain ⟨s, hI⟩ := iota_nest_shift_rel stdLadder hM (n + 1) 0
  simp only [Nat.zero_add] at hI
  have hI_nest : IT stdΩ (baseΩ α) s (nest stdΩ (n + 2) 1) (nest (baseΩ α) (n + 1) 0) := by
    simpa only [show n + 1 + 1 = n + 2 by omega] using hI
  have htr_lim : TRestr stdΩ (baseΩ α 0) (limPart q) := by
    simpa only [baseΩ_zero] using limPart_div_mem_TRestr hα hW
  have htr_nest : TRestr stdΩ (baseΩ α 0) (nest stdΩ (n + 2) 1) := hI_nest.tsub stdLadder hM hhi
  have hx_lt : iotaT stdΩ (baseΩ α) (limPart q) < thetaSup (baseΩ α) (n + 1) 0 := by
    rw [thetaSup_eq_nest hM (Nat.succ_pos n), ← iotaT_eq stdLadder hM hhi hI_nest]
    exact (iotaT_lt_iff stdLadder hM hhi hlo htr_lim htr_nest).2 hlim_lt
  set E := thetaSup (baseΩ α) (n + 1) 0
  have hE_eps : IsEps E := by
    show IsEps (thetaSup (baseΩ α) (n + 1) 0)
    rw [thetaSup_eq_nest hM (Nat.succ_pos n)]
    exact (nest_epsilon_generic hM (Nat.succ_pos n)).1
  have hE_pos : (0 : O) < E := (zero_lt_one.trans (one_lt_of_eps hE_eps))
  have hE_P := eps_principal hE_eps
  have hω_le_E : (ω : O) ≤ E :=
    Ordinal.omega0_le_of_isSuccLimit (eps_limit hE_eps hE_pos)
  have hchi_lt : ((chi (baseΩ α) (iotaT stdΩ (baseΩ α) (limPart q)) : ℕ) : O) < E :=
    (natCast_lt_omega0 _).trans_le hω_le_E
  have hmod_lt : q % ω < E :=
    (Ordinal.mod_lt q omega0_pos.ne').trans_le hω_le_E
  have hexp_lt : iotaT stdΩ (baseΩ α) (limPart q) +
      ((chi (baseΩ α) (iotaT stdΩ (baseΩ α) (limPart q)) : ℕ) : O) + q % ω < E :=
    hE_P.1 (hE_P.1 hx_lt hchi_lt) hmod_lt
  unfold muBase muOp
  rw [baseΩ_one]
  exact opow_lt_eps hE_eps hexp_lt

/-- Specialization to `n = 0` (`towerID 1 = BHO`): every epsilon number `α < BHO` satisfies
`muBase 1 α < nextEps α`. -/
theorem muBase_one_lt_nextEps_of_lt_towerID_one {α : O}
    (hα : IsEps α) (hlt : α < towerID 1) :
    muBase 1 α < nextEps α := by
  rw [← thetaSup_baseΩ_one_eq_nextEps hα]
  exact muBase_one_lt_thetaSup_of_lt_towerID_succ 0 hα hlt

/-- **Uniform-in-`n` Exact Characterization of Wilken's Tower:**
for every `n : ℕ`, `towerID (n + 1) = thetaSup stdΩ (n + 2) 0` is the **exact least** epsilon
number `α < oneInf stdΩ` with `thetaSup (baseΩ α) (n + 1) 0 ≤ muBase 1 α`. -/
theorem towerID_succ_isLeast_muBase (n : ℕ) :
    IsLeast
      {α : O | α < oneInf stdΩ ∧ (ω : O) ^ α = α ∧ thetaSup (baseΩ α) (n + 1) 0 ≤ muBase 1 α}
      (towerID (n + 1)) := by
  refine ⟨⟨towerID_lt_W (n + 1), ?_, (muBase_one_towerID_succ n).ge⟩, ?_⟩
  · rw [towerID_eq_thetaSup]; exact isEps_thetaSup (n + 1)
  · rintro α ⟨_, hα, hge⟩
    by_contra hlt
    push Not at hlt
    exact (muBase_one_lt_thetaSup_of_lt_towerID_succ n hα hlt).not_ge hge

/-- **Exact Wilken-Side Match of `NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu` (`n = 0`):**
`towerID 1 = BHO = thetaSup stdΩ 2 0` is the **exact least** epsilon number `α < oneInf stdΩ`
satisfying `nextEps α ≤ muBase 1 α`. -/
theorem towerID_one_isLeast_muBase_nextEps :
    IsLeast
      {α : O | α < oneInf stdΩ ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muBase 1 α}
      (towerID 1) := by
  refine ⟨⟨towerID_lt_W 1, ?_, muBase_one_towerID_one.ge⟩, ?_⟩
  · rw [towerID_eq_thetaSup]; exact isEps_thetaSup 1
  · rintro α ⟨_, hα, hge⟩
    by_contra hlt
    push Not at hlt
    exact (muBase_one_lt_nextEps_of_lt_towerID_one hα hlt).not_ge hge

end UniformIsLeastTower

/-! ### 3. Direct `HEIGHT (Rich)` and `Stops` bridge corollaries with `NativeMuFirstLevelFinal` -/

section NativeMuBridge

/-- Helper: `nextEps (towerID 1) < towerID 2 = thetaSup stdΩ 3 0`. -/
theorem nextEps_towerID_one_lt_towerID_two :
    nextEps (towerID 1) < towerID 2 := by
  have hle : nextEps (towerID 1) ≤ alphaPlus stdΩ (towerID 1) :=
    nextEps_le_of_lt_eps (HeightRichTowerBands.towerID_lt_alphaPlus_towerID 1)
      (HeightRichTowerBands.isEps_alphaPlus_towerID 1)
  exact hle.trans_lt (alphaPlus_towerID_lt_succ 1)

/-- Helper: `nextEps (towerID 1) * (ω + 1) < thetaSup stdΩ 3 0`. -/
theorem nextEps_towerID_one_mul_lt_thetaSup_three :
    nextEps (towerID 1) * (ω + 1) < thetaSup stdΩ 3 0 := by
  have hlt : nextEps (towerID 1) < thetaSup stdΩ 3 0 := by
    rw [← towerID_eq_thetaSup 2]
    exact nextEps_towerID_one_lt_towerID_two
  have hep : IsEps (thetaSup stdΩ 3 0) := isEps_thetaSup 2
  have hpos : (0 : O) < thetaSup stdΩ 3 0 := (nextEps_pos _).trans hlt
  have hlim := eps_limit hep hpos
  have hω : (ω : O) ≤ nextEps (towerID 1) :=
    Ordinal.omega0_le_of_isSuccLimit (eps_limit (nextEps_isEps _) (nextEps_pos _))
  exact (eps_principal hep).2 hlt (hlim.add_one_lt (hω.trans_lt hlt))

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- **Single-point `HEIGHT (Rich)` bridge at `BHO = towerID 1`:**
if `towerID 1 < A` and native `muVal R` dominates Wilken's `muBase 1` at the single point
`towerID 1 = BHO`, then `nativeChainIndex 1 ≤ towerID 1` and
`chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) < thetaSup stdΩ 3 0`. -/
theorem chainValue_three_lt_thetaSup_three_of_muBase_le_muVal_at_BHO
    (hA : towerID 1 < A)
    (hmu : muBase 1 (towerID 1) ≤ muVal R (towerID 1)) :
    nextEps (towerID 1) ≤ muVal R (towerID 1) ∧
    nativeChainIndex 1 ≤ towerID 1 ∧
    chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) ∧
    chainValue 3 < thetaSup stdΩ 3 0 := by
  have hne_mu : nextEps (towerID 1) ≤ muVal R (towerID 1) := by
    rwa [muBase_one_towerID_one] at hmu
  have heps : (ω : O) ^ towerID 1 = towerID 1 := by
    rw [towerID_eq_thetaSup]; exact isEps_thetaSup 1
  have hle_idx : nativeChainIndex 1 ≤ towerID 1 :=
    (nativeChainIndex_one_isLeast_mu hR).2 ⟨hA, heps, hne_mu⟩
  have hne_le : nextEps (nativeChainIndex 1) ≤ nextEps (towerID 1) := by
    rcases hle_idx.lt_or_eq with hlt | heq
    · exact nextEps_le_of_lt_eps (hlt.trans (lt_nextEps (towerID 1))) (nextEps_isEps (towerID 1))
    · rw [heq]
  have hcv_le : chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) := by
    rw [chainValue_three hR]
    exact mul_le_mul_left hne_le (ω + 1)
  exact ⟨hne_mu, hle_idx, hcv_le, hcv_le.trans_lt nextEps_towerID_one_mul_lt_thetaSup_three⟩

/-- Helper: every epsilon number `E ≤ nativeChainIndex 1` has all earlier walls below `E`
and is fixed by `kappaVal R`. -/
theorem kappa_fixed_of_eps_le_nativeChainIndex_one {E : O}
    (hE_eps : (ω : O) ^ E = E) (hE_le : E ≤ nativeChainIndex 1) :
    (∀ x < E, lhVal x < E) ∧ kappaVal R E = E := by
  have hEA : E < A := hE_le.trans_lt (nativeChainIndex_lt_A 1)
  have hEp : (0 : O) < E := zero_lt_one.trans (one_lt_of_eps hE_eps)
  have hlim : Order.IsSuccLimit E := eps_limit hE_eps hEp
  have hH := firstLevelRelUpTo_of_pair (pairUpTo_all (nativeChainIndex 1))
  have hlh : ∀ x < E, lhVal x < E := by
    intro x hx
    have xA : x < A := hx.trans hEA
    have capβ : ∀ β ≤ x, (ω : O) ^ β = β → ∀ η, (ω : O) ^ η = muVal R β →
        terminalCap R β η < nextEps β := fun β bx ep η hη =>
      terminalCap_lt_next_below_chainIndex hR ((bx.trans_lt hx).trans_le hE_le) ep
        (hH β ((bx.trans_lt hx).trans_le hE_le).le ep) hη
    obtain ⟨M, ME, hM⟩ : ∃ M < E, ∀ β ≤ x, (ω : O) ^ β = β →
        ∀ η, (ω : O) ^ η = muVal R β → terminalCap R β η < M := by
      by_cases hb : ∃ β ≤ x, (ω : O) ^ β = β ∧ x < nextEps β
      · obtain ⟨β₀, b0x, ep0, xb0⟩ := hb
        obtain ⟨η₀, -, hη₀⟩ := muVal_exists_opow hR (b0x.trans_lt xA) ep0
        refine ⟨max (x + 1) (terminalCap R β₀ η₀ + 1),
          max_lt (hlim.add_one_lt hx) (hlim.add_one_lt ?_), ?_⟩
        · exact (capβ β₀ b0x ep0 η₀ hη₀.symm).trans_le
            (nextEps_le_of_lt_eps (b0x.trans_lt hx) hE_eps)
        · intro β bx ep η hη
          by_cases xb : x < nextEps β
          · have e : β = β₀ := by
              rcases lt_trichotomy β β₀ with h | h | h
              · exact absurd ((nextEps_le_of_lt_eps h ep0).trans b0x) (not_le.2 xb)
              · exact h
              · exact absurd ((nextEps_le_of_lt_eps h ep).trans bx) (not_le.2 xb0)
            subst e
            have e' : η = η₀ :=
              (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective (hη.trans hη₀)
            subst e'
            exact (lt_add_one _).trans_le (le_max_right _ _)
          · push Not at xb
            exact (((capβ β bx ep η hη).trans_le xb).trans (lt_add_one x)).trans_le
              (le_max_left _ _)
      · push Not at hb
        exact ⟨x + 1, hlim.add_one_lt hx, fun β bx ep η hη =>
          ((capβ β bx ep η hη).trans_le (hb β bx ep)).trans (lt_add_one x)⟩
    have env := initial_terminal_caps_envelope hR xA hM x le_rfl
    exact env.trans (tower_lt_eps hE_eps (hlim.add_one_lt ((eps_principal hE_eps).1
      (opow_lt_eps hE_eps (hlim.add_one_lt ME)) hx)))
  have hkap : kappaVal R E = E := by
    apply le_antisymm _ (RnKappaRecursion.le_kappaVal hR hEA)
    rw [kappaVal_limit hR hlim hEA]
    refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
    have hk_le : kappaVal R x ≤ lhVal x := kappaVal_le_lhVal hR (hx.trans hEA)
    exact hk_le.trans (hlh x hx).le
  exact ⟨hlh, hkap⟩

/-- **Lower-bound & `Stops` bridge at `BHO = towerID 1`:**
if native `muVal R` stays at or below Wilken's `muBase 1` on all epsilon numbers below `towerID 1`
(and below `A`), then `towerID 1 ≤ nativeChainIndex 1 < A`, `kappaVal R (towerID 1) = towerID 1`,
`Min1 (R 1) (towerID 1)`, `OpenWall R (towerID 1)`, `Stops R (towerID 1)`, and
`towerID 1 < coreBound`. -/
theorem towerID_one_le_nativeChainIndex_one_of_muVal_le_muBase
    (hmu : ∀ α < towerID 1, α < A → (ω : O) ^ α = α → muVal R α ≤ muBase 1 α) :
    towerID 1 ≤ nativeChainIndex 1 ∧
    towerID 1 < A ∧
    kappaVal R (towerID 1) = towerID 1 ∧
    Min1 (R 1) (towerID 1) ∧
    OpenWall R (towerID 1) ∧
    Stops R (towerID 1) ∧
    towerID 1 < coreBound := by
  have hle : towerID 1 ≤ nativeChainIndex 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨hA1, heps1, hne1⟩ := (nativeChainIndex_one_isLeast_mu hR).1
    have hlt_mu := (hmu _ hlt hA1 heps1).trans_lt (muBase_one_lt_nextEps_of_lt_towerID_one heps1 hlt)
    exact hlt_mu.not_ge hne1
  have hA : towerID 1 < A := hle.trans_lt (nativeChainIndex_lt_A 1)
  have heps : (ω : O) ^ towerID 1 = towerID 1 := by
    rw [towerID_eq_thetaSup]; exact isEps_thetaSup 1
  have hkap : kappaVal R (towerID 1) = towerID 1 :=
    (kappa_fixed_of_eps_le_nativeChainIndex_one hR heps hle).2
  have hmin : Min1 (R 1) (towerID 1) := by
    rw [← hkap]; exact (kappaVal_spec hR hA).1
  have hopen : OpenWall R (towerID 1) := (min1_iff_openWall hR _).1 hmin
  have hlim : Order.IsSuccLimit (towerID 1) := by
    rw [towerID_eq_thetaSup]; exact thetaSup_std_isSuccLimit 1
  have hstops : Stops R (towerID 1) := (stops_iff_min1_of_isSuccLimit hR hlim).2 hmin
  have hcore : towerID 1 < coreBound := by
    rw [← hkap]; exact kappaVal_lt_coreBound hR hA
  exact ⟨hle, hA, hkap, hmin, hopen, hstops, hcore⟩

/-- **Exact `nativeChainIndex 1 = BHO` identification:**
if `muVal R α ≤ muBase 1 α` for all epsilon `α < towerID 1` (below `A`) and
`muBase 1 (towerID 1) ≤ muVal R (towerID 1)`, then `nativeChainIndex 1 = towerID 1 = BHO`,
`muVal R (towerID 1) = nextEps (towerID 1) = muBase 1 (towerID 1)`, `Stops R (towerID 1)`,
and `chainValue 3 = nextEps (towerID 1) * (ω + 1) < thetaSup stdΩ 3 0`. -/
theorem nativeChainIndex_one_eq_towerID_one_of_mu_match
    (hlo : ∀ α < towerID 1, α < A → (ω : O) ^ α = α → muVal R α ≤ muBase 1 α)
    (hhi : muBase 1 (towerID 1) ≤ muVal R (towerID 1)) :
    nativeChainIndex 1 = towerID 1 ∧
    muVal R (towerID 1) = nextEps (towerID 1) ∧
    muVal R (towerID 1) = muBase 1 (towerID 1) ∧
    Stops R (towerID 1) ∧
    chainValue 3 = nextEps (towerID 1) * (ω + 1) ∧
    chainValue 3 < thetaSup stdΩ 3 0 := by
  obtain ⟨hle, hA, _, _, _, hstops, _⟩ :=
    towerID_one_le_nativeChainIndex_one_of_muVal_le_muBase hR hlo
  obtain ⟨_, hge, _, hlt3⟩ :=
    chainValue_three_lt_thetaSup_three_of_muBase_le_muVal_at_BHO hR hA hhi
  have heq : nativeChainIndex 1 = towerID 1 := le_antisymm hge hle
  have hmu_eq : muVal R (towerID 1) = nextEps (towerID 1) := by
    rw [← heq]; exact (nativeChainIndex_one_data hR).2.1
  have hcv : chainValue 3 = nextEps (towerID 1) * (ω + 1) := by
    rw [← heq]; exact chainValue_three hR
  exact ⟨heq, hmu_eq, hmu_eq.trans muBase_one_towerID_one.symm, hstops, hcv, hlt3⟩

end NativeMuBridge

/-! ### 4. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmegaMul3 : NONote := ⟨.oadd nOne.val 3 .zero, by decide⟩
private def nPowOmegaMul3 : NONote := ⟨.oadd nOmegaMul3.val 1 .zero, by decide⟩
private def nPowOmegaMul3End : NONote :=
  ⟨.oadd nOmegaMul3.val 1 (.oadd nOne.val 3 nOne.val), by decide⟩
private def nOmegaSqMul2 : NONote := ⟨.oadd nTwo.val 2 .zero, by decide⟩
private def nPowOmegaSqMul2 : NONote := ⟨.oadd nOmegaSqMul2.val 1 .zero, by decide⟩
private def nPowOmegaSqMul2End : NONote :=
  ⟨.oadd nOmegaSqMul2.val 1 (.oadd nTwo.val 2 nTwo.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω · 3)) = ω ^ (ω · 3) + ω · 3 + 1`. -/
theorem r1calc_endpoint_pow_omega_mul3 :
    endpoint nPowOmegaMul3.val = nPowOmegaMul3End.val := by decide

theorem r1calc_interval_pow_omega_mul3 :
    intervalCheck nPowOmegaMul3 nPowOmegaMul3End = true := by decide

/-- Below `ε₀`: `endpoint (ω ^ (ω² · 2)) = ω ^ (ω² · 2) + ω² · 2 + 2`. -/
theorem r1calc_endpoint_pow_omegaSq_mul2 :
    endpoint nPowOmegaSqMul2.val = nPowOmegaSqMul2End.val := by decide

theorem r1calc_interval_pow_omegaSq_mul2 :
    intervalCheck nPowOmegaSqMul2 nPowOmegaSqMul2End = true := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact

#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.thetaSup_baseΩ_one_eq_nextEps
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.nest_baseΩ_one_eq_nextEps
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.muBase_one_towerID_zero
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.muBase_one_towerID_succ
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.muBase_one_towerID_one
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.nextEps_lt_muBase_towerID_succ_succ
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.arg0_lt_nest_of_lt_towerID
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.muBase_one_lt_thetaSup_of_lt_towerID_succ
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.towerID_succ_isLeast_muBase
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.towerID_one_isLeast_muBase_nextEps
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.chainValue_three_lt_thetaSup_three_of_muBase_le_muVal_at_BHO
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.kappa_fixed_of_eps_le_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.towerID_one_le_nativeChainIndex_one_of_muVal_le_muBase
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.nativeChainIndex_one_eq_towerID_one_of_mu_match
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.r1calc_endpoint_pow_omega_mul3
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.r1calc_interval_pow_omega_mul3
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.r1calc_endpoint_pow_omegaSq_mul2
#print axioms LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact.r1calc_interval_pow_omegaSq_mul2
