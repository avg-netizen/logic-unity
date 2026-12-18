import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.HeightThetaSvo
import LogicUnity.CrossRepo.HeightStopsUniformLower
import LogicUnity.CrossRepo.RnTernaryVeblen
import LogicUnity.CrossRepo.Wilken2021LimCompare
import R1Calculator

/-!
# HEIGHT (`Stops`): Exact Wilken Collapse `ϑ²₀(Ω₁²·ω) = φ(ω, 0, 0)` and Unconditional Native
`Stops` / `κ`-Fixed Points / Epsilon-Band Closure through `φ(ω, 0, 0)`

Advances Queue 1 of `ROADMAP.md` (**HEIGHT**, `C = W`, `Stops` priority):

1. **Exact Wilken `ϑ²₀` collapses at `Ω₁² · (j + 1)` and `Ω₁² · ω`:**
   - `theta_std_two_zero_opow_two_mul_nat`: for every `j : ℕ`,
     `theta stdΩ 2 0 (Ω₁ ^ 2 * (j + 1)) = RnTernaryVeblen.sec (j + 1) 0 = V (ω^·) [j + 1, 0] 0`.
   - `theta_std_two_zero_opow_two_mul_omega`:
     `theta stdΩ 2 0 (Ω₁ ^ 2 * ω) = RnTernaryVeblen.phiOmega00 = V (ω^·) [ω, 0] 0`.
   - `theta_poly_lt_phiOmega00`: for every base-`Ω₁` polynomial `poly l y < Ω₁^2 * ω` with
     coefficients `< phiOmega00`, `theta stdΩ 2 0 (poly l y) < phiOmega00`.

2. **Unconditional pure-`R₂` native `Stops` / `κ`-fixedness and epsilon-band closure below
   `nativeChainIndex 1`:**
   - Combining `NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu` (`A-R1578`) and
     `RelativeBelowEpsilonCaps` (`A-R1576`), every epsilon number `β ≤ nativeChainIndex 1`
     satisfies `β < A`, `kappaVal R β = β`, `Min1 (R 1) β`, `OpenWall R β`, `Stops R β`,
     `β < coreBound`, `R 1 β (β + 1)`, `¬ HardWall R β`, and `∀ y > β, ¬ R 2 β y`.
   - Every epsilon number `β < nativeChainIndex 1` additionally satisfies `muVal R β < nextEps β`,
     `lhVal β < nextEps β`, and exact closure of `[0, nextEps β)` under `componentEnd` and
     `nextOpenWall`.

3. **Unconditional instantiation through `φ(ω, 0, 0) = ϑ²₀(Ω₁² · ω)` and exact `svoWall 0, 1`:**
   - Via `RnTernaryVeblen.phiOmega00_le_valueIndex_chain2`, `theta stdΩ 2 0 (Ω₁^2 * ω) =
     phiOmega00 ≤ nativeChainIndex 1 < A < coreBound`.
   - Unconditional `κ`-fixedness, `OpenWall`, and `Stops` for `φ(ω, 0, 0) = ϑ²₀(Ω₁² · ω)`,
     every `φ(j + 1, 0, 0) = ϑ²₀(Ω₁² · (j + 1))`, every ternary Veblen epsilon `tveb j a b ≤ φ(ω, 0, 0)`,
     and every `ϑ²₀(poly l y)` below `Ω₁² · ω` with coefficients `< φ(ω, 0, 0)`, plus epsilon-band
     closure for all strictly smaller ones.
   - Exact unconditional evaluation of the first two `HeightStopsUniformLower.svoWall` values:
     `svoWall 0 = svoStep 0 = ϑ²₀(Ω₁)` and `svoWall 1 = svoStep 1 = Γ₀ = ϑ²₀(Ω₁²)`.

4. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightStopsTernaryVeblen

open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A)
open LogicUnity.CrossRepo.DotWilkenHeight (nativeChainIndex)
open LogicUnity.CrossRepo.NativeMuFirstLevel (nativeChainIndex_one_isLeast_mu nextEps_spec)
open LogicUnity.CrossRepo.RelativeBelowEpsilon (NextEps eps_isSuccLimit nextEps_le)
open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps
  (kappa_fixed_of_charts_below_nextEps wall_lt_eps_of_mu_lt_nextEps)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsUniformLower
  (svoWall svoWall_eq componentEnd nextOpenWall nextOpenWall_le_of_min1 lt_nextOpenWall)
open LogicUnity.CrossRepo.HeightThetaSvo
  (omega0_lt_Ω₁ one_lt_Ω₁ Ω₁_pos Ω₁_lt_Ω₂ mul_lt_Ω₂
   theta_std_two_one_mul_add theta_std_two_zero_lt_Ω₁
   poly poly_cons poly_allzero poly_pad poly_mem_C poly_lt_iff_lex
   poly_lt_Ω₁_implies_allzero PolyLt polyLt_of_hull
   V_le_theta_poly theta_poly_le_V_succ V_lt_of_lexLt
   theta_std_two_zero_opow_nat)
open LogicUnity.CrossRepo.RnTernaryVeblen
  (F F_normal F_pos sec sec_eq_V sec_one_eq_gamma sec_lt_phiOmega00 phiOmega00
   phiOmega00_eq_iSup omega0_opow_phiOmega00 tveb omega0_opow_tveb
   phiOmega00_le_valueIndex_chain2)
open LogicUnity.CrossRepo.FiniteArityVeblen
  (V LexLt V_pad base_fixes svoStep one_lt_svoStep)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_spec kappaVal_lt_coreBound)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking
  (not_rowTwo_of_min1 rowOne_succ_of_limit_min1)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open scoped Ordinal

local notation "Ω₁" => stdΩ 1
private abbrev rows := RnWilken313.rows
private theorem hR0 : presents (· ≤ 2) false rows := RnWilken313.presents_rows

/-! ### 1. Exact Wilken `ϑ²₀` collapses at `Ω₁² · (j + 1)` and `Ω₁² · ω` -/

section WilkenTernaryCollapses

private theorem opow_two_mul_nat_eq_poly (j : ℕ) :
    Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O) = poly [((j + 1 : ℕ) : O), 0] 0 := by
  rw [poly_cons, List.length_singleton,
    poly_allzero (fun c hc => by simp only [List.mem_singleton] at hc; exact hc), add_zero]
  norm_num

private theorem nat_succ_lt_Ω₁ (j : ℕ) : ((j + 1 : ℕ) : O) < Ω₁ :=
  (Ordinal.natCast_lt_omega0 (j + 1)).trans omega0_lt_Ω₁

private theorem sec_succ_fix (j : ℕ) : (ω : O) ^ sec (j + 1) 0 = sec (j + 1) 0 := by
  rw [sec_eq_V]
  exact base_fixes F_normal F_pos (by exact_mod_cast Nat.succ_pos j) [0] 0

private theorem nat_lt_sec_succ (j n : ℕ) : (n : O) < sec (j + 1) 0 := by
  have h1 : (1 : O) < sec (j + 1) 0 := by
    have h0 : (0 : O) < sec (j + 1) 0 := RnTernaryVeblen.sec_pos (j + 1)
    have hlim : IsSuccLimit (sec (j + 1) 0) := eps_isSuccLimit (sec_succ_fix j)
    simpa using hlim.succ_lt h0
  have hω : (ω : O) < sec (j + 1) 0 := by
    calc (ω : O) = ω ^ (1 : O) := (Ordinal.opow_one ω).symm
      _ < ω ^ sec (j + 1) 0 := (isNormal_opow one_lt_omega0).strictMono h1
      _ = sec (j + 1) 0 := sec_succ_fix j
  exact (Ordinal.natCast_lt_omega0 n).trans hω

/-- **Exact Wilken `ϑ²₀` collapse at `Ω₁² · (j + 1)`:**
`theta stdΩ 2 0 (Ω₁^2 * (j + 1)) = V (ω^·) [j + 1, 0] 0 = sec (j + 1) 0` for all `j : ℕ`. -/
theorem theta_std_two_zero_opow_two_mul_nat (j : ℕ) :
    theta stdΩ 2 0 (Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O)) = sec (j + 1) 0 := by
  have hω_norm : Order.IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
  have hω_pos : (0 : O) < ω ^ (0 : O) := Ordinal.opow_pos 0 omega0_pos
  let l₀ : List O := [((j + 1 : ℕ) : O), 0]
  have hl₀_Ω₁ : ∀ c ∈ l₀, c < Ω₁ := by
    intro c hc
    simp only [l₀, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact nat_succ_lt_Ω₁ j
    · exact Ω₁_pos
  have hpoly : Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O) = poly l₀ 0 := opow_two_mul_nat_eq_poly j
  have hlower : sec (j + 1) 0 ≤ theta stdΩ 2 0 (Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O)) := by
    rw [hpoly, sec_eq_V]
    exact V_le_theta_poly hl₀_Ω₁ Ω₁_pos
  have hA_lt : Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O) < Ω₁ ^ (ω : O) := by
    have h1 : Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O) < Ω₁ ^ (2 : O) * Ω₁ :=
      (Ordinal.isNormal_mul_right (Ordinal.opow_pos (2 : O) Ω₁_pos)).strictMono (nat_succ_lt_Ω₁ j)
    have h2 : Ω₁ ^ (2 : O) * Ω₁ = Ω₁ ^ (3 : O) := by
      rw [← Ordinal.opow_succ, show Order.succ (2 : O) = (3 : O) by norm_num]
    have h3 : Ω₁ ^ (3 : O) < Ω₁ ^ (ω : O) :=
      (isNormal_opow one_lt_Ω₁).strictMono (by exact_mod_cast Ordinal.natCast_lt_omega0 3)
    exact h1.trans (h2 ▸ h3)
  have hB_lt : sec (j + 1) 0 < Ω₁ :=
    hlower.trans_lt (theta_std_two_zero_lt_Ω₁ (hpoly ▸ poly_mem_C Ω₁_pos le_rfl hl₀_Ω₁ Ω₁_pos))
  have h1_lt_B : (1 : O) < sec (j + 1) 0 := by simpa using nat_lt_sec_succ j 1
  have hB_pos : (0 : O) < sec (j + 1) 0 := zero_lt_one.trans h1_lt_B
  have hB_fix : ω ^ sec (j + 1) 0 = sec (j + 1) 0 := sec_succ_fix j
  have hB_prin : IsPrincipal (· + ·) (sec (j + 1) 0) :=
    hB_fix ▸ isPrincipal_add_omega0_opow (sec (j + 1) 0)
  have hB_opow : ∀ r < sec (j + 1) 0, ω ^ r < sec (j + 1) 0 := fun r hr => by
    rw [← hB_fix]; exact hω_norm.strictMono hr
  have hl₀_B : ∀ c ∈ l₀, c < sec (j + 1) 0 := by
    intro c hc
    simp only [l₀, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact nat_lt_sec_succ j (j + 1)
    · exact hB_pos
  have hPoly_C : ∀ {u : O},
      C stdΩ 2 0 (Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O)) (sec (j + 1) 0) u →
      PolyLt (sec (j + 1) 0) u := by
    refine polyLt_of_hull hB_pos hB_lt.le hB_prin hB_opow ?_
    intro ξ hξ hPξ
    obtain ⟨l', y', hl', hy', rfl⟩ := hPξ (hξ.trans hA_lt)
    let m := max l'.length l₀.length
    let l'_pad := List.replicate (m - l'.length) 0 ++ l'
    let l₀_pad := List.replicate (m - l₀.length) 0 ++ l₀
    have hlen : l'_pad.length = l₀_pad.length := by
      simp only [l'_pad, l₀_pad, List.length_append, List.length_replicate]; omega
    have hl'_pad_B : ∀ c ∈ l'_pad, c < sec (j + 1) 0 := by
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
    have hy'1_B : y' + 1 < sec (j + 1) 0 := hB_prin hy' h1_lt_B
    have hB_eq : sec (j + 1) 0 = V (ω ^ ·) l₀_pad 0 := by
      rw [sec_eq_V]; simp only [l₀_pad, l₀, V_pad hω_norm hω_pos]
    have hV_lt_B : V (ω ^ ·) l'_pad (y' + 1) < sec (j + 1) 0 := by
      rw [hB_eq]
      exact V_lt_of_lexLt hω_norm hω_pos hlen hlex
        (fun c hc => hB_eq ▸ hl'_pad_B c hc) (hB_eq ▸ hy'1_B)
    have hθ_le : theta stdΩ 2 0 (poly l'_pad y') ≤ V (ω ^ ·) l'_pad (y' + 1) :=
      theta_poly_le_V_succ (fun c hc => (hl'_pad_B c hc).trans hB_lt) (hy'.trans hB_lt)
        (hV_lt_B.trans hB_lt)
    rw [poly_pad] at hθ_le
    exact hθ_le.trans_lt hV_lt_B
  have hclosed : ∀ z, C stdΩ 2 0 (Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O)) (sec (j + 1) 0) z →
      z < Ω₁ → z < sec (j + 1) 0 := by
    intro z hz hz_Ω₁
    have hz_opow : z < Ω₁ ^ (ω : O) :=
      hz_Ω₁.trans (by simpa [Ordinal.opow_one] using (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l', y', _, hy', rfl⟩ := hPoly_C hz hz_opow
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero hz_Ω₁)]
    exact hy'
  have hupper : theta stdΩ 2 0 (Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O)) ≤ sec (j + 1) 0 :=
    theta_le_of_candidate (by omega)
      ⟨hB_lt, hclosed, hpoly ▸ poly_mem_C hB_pos hB_lt.le hl₀_B hB_pos⟩
  exact le_antisymm hupper hlower

private theorem opow_two_mul_omega_eq_theta1 :
    Ω₁ ^ (2 : O) * (ω : O) = theta stdΩ 2 1 (Ω₁ + 1) := by
  have h := theta_std_two_one_mul_add one_lt_Ω₁ one_lt_Ω₁
  rw [mul_one, show (1 : O) + 1 = 2 by norm_num, Ordinal.opow_one] at h
  exact h.symm

private theorem opow_two_mul_omega_mem_C {A B : O} (h1 : (1 : O) < B) :
    C stdΩ 2 0 A B (Ω₁ ^ (2 : O) * (ω : O)) := by
  rw [opow_two_mul_omega_eq_theta1]
  have harg_lt : Ω₁ + 1 < stdΩ 3 := by
    have hsum : Ω₁ + 1 < stdΩ 2 := stdLadder.principal 2 Ω₁_lt_Ω₂ (one_lt_Ω₁.trans Ω₁_lt_Ω₂)
    exact hsum.trans (stdLadder.lt_succ 2)
  have h0_lt : (0 : O) < stdΩ 3 := zero_lt_one.trans (one_lt_Ω₁.trans (Ω₁_lt_Ω₂.trans (stdLadder.lt_succ 2)))
  have hΩ₁_mem : C stdΩ 2 0 A B Ω₁ := by
    rw [← theta_zero (by omega) stdLadder (n := 2) (m := 1)]
    exact Hull.high (k := 1) (by omega) (by omega) h0_lt (Hull.lowβ (zero_lt_one.trans h1))
  refine Hull.high (k := 1) (by omega) (by omega) harg_lt ?_
  exact Hull.add hΩ₁_mem (Hull.lowβ h1)

theorem phiOmega00_lt_Ω₁ : phiOmega00 < Ω₁ := by
  rw [phiOmega00_eq_iSup]
  refine stdLadder.iSup_nat_lt fun j => ?_
  cases j with
  | zero =>
    have h0 : sec 0 0 = 1 := by
      rw [RnTernaryVeblen.sec_zero_eq]; simp [F]
    rw [h0]; exact one_lt_Ω₁
  | succ j =>
    rw [← theta_std_two_zero_opow_two_mul_nat j]
    have hl₀_Ω₁ : ∀ c ∈ ([((j + 1 : ℕ) : O), 0] : List O), c < Ω₁ := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact nat_succ_lt_Ω₁ j
      · exact Ω₁_pos
    exact theta_std_two_zero_lt_Ω₁
      (opow_two_mul_nat_eq_poly j ▸ poly_mem_C Ω₁_pos le_rfl hl₀_Ω₁ Ω₁_pos)

private theorem list_lt_phiOmega00_bound (l : List O) (hl : ∀ c ∈ l, c < phiOmega00) :
    ∃ k : ℕ, ∀ c ∈ l, c < sec (k + 1) 0 := by
  induction l with
  | nil => exact ⟨0, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a tl ih =>
    obtain ⟨k₁, hk₁⟩ := ih (fun c hc => hl c (List.mem_cons_of_mem a hc))
    have ha : a < phiOmega00 := hl a (List.mem_cons_self ..)
    rw [phiOmega00_eq_iSup] at ha
    obtain ⟨k₂, hk₂⟩ := Ordinal.lt_iSup_iff.1 ha
    refine ⟨max k₁ k₂, fun c hc => ?_⟩
    have hsec_mono : ∀ {m n : ℕ}, m ≤ n → sec m 0 ≤ sec n 0 := by
      intro m n hmn
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · have hmem : sec n 0 ∈ Set.range (FiniteArityVeblen.Sec 1 F (n : O)) := ⟨0, rfl⟩
        have hfix := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading 0 F_normal F_pos
          (Nat.cast_ne_zero.mpr (by omega))).1 hmem (m : O) (by exact_mod_cast hlt)
        have hfix' : tveb m (sec n 0) 0 = sec n 0 := by
          simpa [tveb, sec, FiniteArityVeblen.Sec, FiniteArityVeblen.V,
            LogicUnity.Lanes.AstraA6.leadingCoordinates,
            LogicUnity.Lanes.AstraA6.finiteVeblen] using hfix
        rw [← hfix', show sec m 0 = tveb m 0 0 by rw [tveb, veblenWith_zero]]
        exact (isNormal_veblenWith_zero (RnTernaryVeblen.sec_normal m)
          (RnTernaryVeblen.sec_pos m)).monotone zero_le
    rcases List.mem_cons.1 hc with rfl | hct
    · exact hk₂.trans_le (hsec_mono (by omega))
    · exact (hk₁ c hct).trans_le (hsec_mono (by omega))

/-- For any base-`Ω₁` polynomial `poly l y < Ω₁^2 * ω` with coefficients `< phiOmega00`,
its `ϑ²₀`-collapse lies strictly below `phiOmega00`. -/
theorem theta_poly_lt_phiOmega00 {l : List O} {y : O}
    (hl : ∀ c ∈ l, c < phiOmega00) (hy : y < phiOmega00)
    (hlt : poly l y < Ω₁ ^ (2 : O) * (ω : O)) :
    theta stdΩ 2 0 (poly l y) < phiOmega00 := by
  have hω_norm : Order.IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
  have hω_pos : (0 : O) < ω ^ (0 : O) := Ordinal.opow_pos 0 omega0_pos
  have hB_lt : phiOmega00 < Ω₁ := phiOmega00_lt_Ω₁
  have h1_lt_B : (1 : O) < phiOmega00 :=
    (show (1 : O) < sec 1 0 by simpa using nat_lt_sec_succ 0 1).trans (sec_lt_phiOmega00 1)
  have hB_pos : (0 : O) < phiOmega00 := zero_lt_one.trans h1_lt_B
  have hB_prin : IsPrincipal (· + ·) phiOmega00 :=
    omega0_opow_phiOmega00 ▸ isPrincipal_add_omega0_opow phiOmega00
  have hmul_sup : Ω₁ ^ (2 : O) * (ω : O) = ⨆ n : ℕ, Ω₁ ^ (2 : O) * ((n + 1 : ℕ) : O) := by
    apply le_antisymm
    · rw [← Ordinal.iSup_natCast]
      rw [(Ordinal.isNormal_mul_right (Ordinal.opow_pos (2 : O) Ω₁_pos)).map_iSup
        Ordinal.bddAbove_of_small]
      refine Ordinal.iSup_le fun n => ?_
      exact (mul_le_mul_right (by exact_mod_cast Nat.le_succ n) _).trans
        (Ordinal.le_iSup (fun k : ℕ => Ω₁ ^ (2 : O) * ((k + 1 : ℕ) : O)) n)
    · exact Ordinal.iSup_le fun n =>
        mul_le_mul_right (Ordinal.natCast_lt_omega0 (n + 1)).le _
  rw [hmul_sup] at hlt
  obtain ⟨j₀, hj₀⟩ := Ordinal.lt_iSup_iff.1 hlt
  obtain ⟨k_l, hk_l⟩ := list_lt_phiOmega00_bound l hl
  have hy1 : y + 1 < phiOmega00 := hB_prin hy h1_lt_B
  obtain ⟨k_y, hk_y⟩ := list_lt_phiOmega00_bound [y + 1] (fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; exact hy1)
  let k := max j₀ (max k_l k_y)
  have hsec_mono : ∀ {m n : ℕ}, m ≤ n → sec m 0 ≤ sec n 0 := by
    intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt'
    · exact le_rfl
    · have hmem : sec n 0 ∈ Set.range (FiniteArityVeblen.Sec 1 F (n : O)) := ⟨0, rfl⟩
      have hfix := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading 0 F_normal F_pos
        (Nat.cast_ne_zero.mpr (by omega))).1 hmem (m : O) (by exact_mod_cast hlt')
      have hfix' : tveb m (sec n 0) 0 = sec n 0 := by
        simpa [tveb, sec, FiniteArityVeblen.Sec, FiniteArityVeblen.V,
          LogicUnity.Lanes.AstraA6.leadingCoordinates,
          LogicUnity.Lanes.AstraA6.finiteVeblen] using hfix
      rw [← hfix', show sec m 0 = tveb m 0 0 by rw [tveb, veblenWith_zero]]
      exact (isNormal_veblenWith_zero (RnTernaryVeblen.sec_normal m)
        (RnTernaryVeblen.sec_pos m)).monotone zero_le
  have hlt_k : poly l y < poly [((k + 1 : ℕ) : O), 0] 0 := by
    rw [← opow_two_mul_nat_eq_poly k]
    exact hj₀.trans_le (mul_le_mul_right (by exact_mod_cast (show j₀ + 1 ≤ k + 1 by omega)) _)
  let l₀ : List O := [((k + 1 : ℕ) : O), 0]
  let m := max l.length l₀.length
  let l_pad := List.replicate (m - l.length) 0 ++ l
  let l₀_pad := List.replicate (m - l₀.length) 0 ++ l₀
  have hlen : l_pad.length = l₀_pad.length := by
    simp only [l_pad, l₀_pad, List.length_append, List.length_replicate]; omega
  have hsec_pos : (0 : O) < sec (k + 1) 0 := RnTernaryVeblen.sec_pos (k + 1)
  have hl_pad_sec : ∀ c ∈ l_pad, c < sec (k + 1) 0 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [List.eq_of_mem_replicate hc]; exact hsec_pos
    · exact (hk_l c hc).trans_le (hsec_mono (by omega))
  have hl₀_pad_Ω₁ : ∀ c ∈ l₀_pad, c < Ω₁ := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [List.eq_of_mem_replicate hc]; exact Ω₁_pos
    · simp only [l₀, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact nat_succ_lt_Ω₁ k
      · exact Ω₁_pos
  have hsec_lt_Ω₁ : sec (k + 1) 0 < Ω₁ := (sec_lt_phiOmega00 (k + 1)).trans hB_lt
  have hy1_sec : y + 1 < sec (k + 1) 0 :=
    (hk_y (y + 1) (List.mem_singleton_self _)).trans_le (hsec_mono (by omega))
  have hlt_pad : poly l_pad y < poly l₀_pad 0 := by
    rw [poly_pad, poly_pad]; exact hlt_k
  have hlex : LexLt l_pad l₀_pad := by
    rcases (poly_lt_iff_lex hlen (fun c hc => (hl_pad_sec c hc).trans hsec_lt_Ω₁)
        hl₀_pad_Ω₁ (hy.trans hB_lt) Ω₁_pos).mp hlt_pad with h | ⟨_, h0⟩
    · exact h
    · exact (not_lt_bot h0).elim
  have hsec_eq : sec (k + 1) 0 = V (ω ^ ·) l₀_pad 0 := by
    rw [sec_eq_V]; simp only [l₀_pad, l₀, V_pad hω_norm hω_pos]
  have hV_lt : V (ω ^ ·) l_pad (y + 1) < sec (k + 1) 0 := by
    rw [hsec_eq]
    exact V_lt_of_lexLt hω_norm hω_pos hlen hlex
      (fun c hc => hsec_eq ▸ hl_pad_sec c hc) (hsec_eq ▸ hy1_sec)
  have hθ_le : theta stdΩ 2 0 (poly l_pad y) ≤ V (ω ^ ·) l_pad (y + 1) :=
    theta_poly_le_V_succ (fun c hc => (hl_pad_sec c hc).trans hsec_lt_Ω₁) (hy.trans hB_lt)
      (hV_lt.trans hsec_lt_Ω₁)
  rw [poly_pad] at hθ_le
  exact (hθ_le.trans_lt hV_lt).trans (sec_lt_phiOmega00 (k + 1))

/-- **Exact Wilken `ϑ²₀` collapse at `Ω₁² · ω`:**
`theta stdΩ 2 0 (Ω₁^2 * ω) = phiOmega00 = V (ω^·) [ω, 0] 0`. -/
theorem theta_std_two_zero_opow_two_mul_omega :
    theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) = phiOmega00 := by
  have hω_norm : Order.IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
  have hB_lt : phiOmega00 < Ω₁ := phiOmega00_lt_Ω₁
  have h1_lt_B : (1 : O) < phiOmega00 :=
    (show (1 : O) < sec 1 0 by simpa using nat_lt_sec_succ 0 1).trans (sec_lt_phiOmega00 1)
  have hB_pos : (0 : O) < phiOmega00 := zero_lt_one.trans h1_lt_B
  have hB_fix : ω ^ phiOmega00 = phiOmega00 := omega0_opow_phiOmega00
  have hB_prin : IsPrincipal (· + ·) phiOmega00 :=
    hB_fix ▸ isPrincipal_add_omega0_opow phiOmega00
  have hB_opow : ∀ r < phiOmega00, ω ^ r < phiOmega00 := fun r hr => by
    rw [← hB_fix]; exact hω_norm.strictMono hr
  have hA_lt : Ω₁ ^ (2 : O) * (ω : O) < Ω₁ ^ (ω : O) := by
    have h1 : Ω₁ ^ (2 : O) * (ω : O) < Ω₁ ^ (2 : O) * Ω₁ :=
      (Ordinal.isNormal_mul_right (Ordinal.opow_pos (2 : O) Ω₁_pos)).strictMono omega0_lt_Ω₁
    have h2 : Ω₁ ^ (2 : O) * Ω₁ = Ω₁ ^ (3 : O) := by
      rw [← Ordinal.opow_succ, show Order.succ (2 : O) = (3 : O) by norm_num]
    have h3 : Ω₁ ^ (3 : O) < Ω₁ ^ (ω : O) :=
      (isNormal_opow one_lt_Ω₁).strictMono (by exact_mod_cast Ordinal.natCast_lt_omega0 3)
    exact h1.trans (h2 ▸ h3)
  have hPoly_C : ∀ {u : O},
      C stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) phiOmega00 u → PolyLt phiOmega00 u := by
    refine polyLt_of_hull hB_pos hB_lt.le hB_prin hB_opow ?_
    intro ξ hξ hPξ
    obtain ⟨l', y', hl', hy', rfl⟩ := hPξ (hξ.trans hA_lt)
    exact theta_poly_lt_phiOmega00 hl' hy' hξ
  have hclosed : ∀ z, C stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) phiOmega00 z →
      z < Ω₁ → z < phiOmega00 := by
    intro z hz hz_Ω₁
    have hz_opow : z < Ω₁ ^ (ω : O) :=
      hz_Ω₁.trans (by simpa [Ordinal.opow_one] using (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l', y', _, hy', rfl⟩ := hPoly_C hz hz_opow
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero hz_Ω₁)]
    exact hy'
  have hupper : theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) ≤ phiOmega00 :=
    theta_le_of_candidate (by omega) ⟨hB_lt, hclosed, opow_two_mul_omega_mem_C h1_lt_B⟩
  have hlower : phiOmega00 ≤ theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) := by
    have hθ_lt : theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) < Ω₁ := hupper.trans_lt hB_lt
    have hθ_pos : (0 : O) < theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) :=
      zero_lt_one.trans_le
        (by simpa [stdΩ] using Omega_le_theta (by omega) stdLadder (α := Ω₁ ^ (2 : O) * (ω : O)))
    have harg_pos : (0 : O) < Ω₁ ^ (2 : O) * (ω : O) :=
      (Ordinal.opow_pos (2 : O) Ω₁_pos).trans_le (Ordinal.le_mul_left _ omega0_pos)
    have h1_lt_θ : (1 : O) < theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) := by
      have h0_eq : theta stdΩ 2 0 0 = 1 := theta_zero (by omega) stdLadder
      rw [← h0_eq]
      exact theta_lt_theta (by omega) harg_pos hθ_lt (Hull.lowβ hθ_pos)
        (theta_std_two_zero_lt_Ω₁ (Hull.lowβ Ω₁_pos))
    have hnat_lt_θ : ∀ n : ℕ, (n : O) < theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) := by
      intro n
      induction n with
      | zero => exact hθ_pos
      | succ n ih =>
        rw [Nat.cast_succ]
        have hprin := theta_principal (n := 2) (m := 0) (by omega) stdLadder
          (α := Ω₁ ^ (2 : O) * (ω : O))
        exact hprin ih h1_lt_θ
    rw [phiOmega00_eq_iSup]
    refine Ordinal.iSup_le fun j => ?_
    have hsucc : sec j 0 ≤ sec (j + 1) 0 := by
      have hmem : sec (j + 1) 0 ∈ Set.range (FiniteArityVeblen.Sec 1 F ((j + 1 : ℕ) : O)) := ⟨0, rfl⟩
      have hfix := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading 0 F_normal F_pos
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))).1 hmem (j : O)
        (by exact_mod_cast Nat.lt_succ_self j)
      have hfix' : tveb j (sec (j + 1) 0) 0 = sec (j + 1) 0 := by
        simpa [tveb, sec, FiniteArityVeblen.Sec, FiniteArityVeblen.V,
          LogicUnity.Lanes.AstraA6.leadingCoordinates,
          LogicUnity.Lanes.AstraA6.finiteVeblen] using hfix
      rw [← hfix', show sec j 0 = tveb j 0 0 by rw [tveb, veblenWith_zero]]
      exact (isNormal_veblenWith_zero (RnTernaryVeblen.sec_normal j)
        (RnTernaryVeblen.sec_pos j)).monotone zero_le
    refine hsucc.trans ?_
    rw [← theta_std_two_zero_opow_two_mul_nat j]
    have hlt_arg : Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O) < Ω₁ ^ (2 : O) * (ω : O) :=
      (Ordinal.isNormal_mul_right (Ordinal.opow_pos (2 : O) Ω₁_pos)).strictMono
        (Ordinal.natCast_lt_omega0 (j + 1))
    have hl₀_θ : ∀ c ∈ ([((j + 1 : ℕ) : O), 0] : List O),
        c < theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hnat_lt_θ (j + 1)
      · exact hθ_pos
    have harg_mem : C stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O))
        (theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)))
        (Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O)) :=
      opow_two_mul_nat_eq_poly j ▸ poly_mem_C hθ_pos hθ_lt.le hl₀_θ hθ_pos
    have hθj_lt : theta stdΩ 2 0 (Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O)) < Ω₁ := by
      rw [theta_std_two_zero_opow_two_mul_nat j]
      exact (sec_lt_phiOmega00 (j + 1)).trans hB_lt
    exact (theta_lt_theta (by omega) hlt_arg hθ_lt harg_mem hθj_lt).le
  exact le_antisymm hupper hlower

end WilkenTernaryCollapses

/-! ### 2. Unconditional pure-`R₂` `κ`-fixedness, `Stops`, and epsilon-band closure below `α₁` -/

section BelowFirstChainIndex

/-- Every epsilon number `β < nativeChainIndex 1` has `muVal R β < nextEps β`. -/
theorem muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one
    {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ_lt : β < nativeChainIndex 1) (hep : (ω : O) ^ β = β) :
    muVal R β < nextEps β := by
  have hleast := nativeChainIndex_one_isLeast_mu hR
  by_contra hge
  have hmem : β ∈ {α : O | α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α} :=
    ⟨hβ_lt.trans hleast.1.1, hep, not_lt.1 hge⟩
  exact (hleast.2 hmem).not_gt hβ_lt

/-- Every epsilon number `β ≤ nativeChainIndex 1` is fixed by `kappaVal R`. -/
theorem kappa_fixed_of_eps_le_nativeChainIndex_one
    {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ_le : β ≤ nativeChainIndex 1) (hep : (ω : O) ^ β = β) :
    kappaVal R β = β := by
  have hleast := nativeChainIndex_one_isLeast_mu hR
  refine kappa_fixed_of_charts_below_nextEps hR (hβ_le.trans_lt hleast.1.1) hep ?_
  intro γ hγβ hγep l hl
  have hlt : muVal R γ < nextEps γ :=
    muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one hR (hγβ.trans_le hβ_le) hγep
  have hle : nextEps γ ≤ l :=
    nextEps_le (nextEps_spec γ) hl.1 hl.2.1
  exact hlt.trans_le hle

/-- Full unconditional native `Stops` / `OpenWall` / `Min1` profile for every epsilon number
`β ≤ nativeChainIndex 1`. -/
theorem stops_profile_of_eps_le_nativeChainIndex_one
    {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ_le : β ≤ nativeChainIndex 1) (hep : (ω : O) ^ β = β) :
    β < A ∧
    kappaVal R β = β ∧
    Min1 (R 1) β ∧
    OpenWall R β ∧
    Stops R β ∧
    β < coreBound ∧
    R 1 β (β + 1) ∧
    ¬ HardWall R β ∧
    ∀ y > β, ¬ R 2 β y := by
  have hleast := nativeChainIndex_one_isLeast_mu hR
  have hβA : β < A := hβ_le.trans_lt hleast.1.1
  have hkap : kappaVal R β = β := kappa_fixed_of_eps_le_nativeChainIndex_one hR hβ_le hep
  have hmin : Min1 (R 1) β := hkap ▸ (kappaVal_spec hR hβA).1
  have hopen : OpenWall R β := (min1_iff_openWall hR β).1 hmin
  have hlim : IsSuccLimit β := eps_isSuccLimit hep
  have hstops : Stops R β := (stops_iff_min1_of_isSuccLimit hR hlim).2 hmin
  have hcb : β < coreBound := hkap ▸ kappaVal_lt_coreBound hR hβA
  have hsucc : R 1 β (β + 1) := rowOne_succ_of_limit_min1 hR hlim hmin
  have hnhw : ¬ HardWall R β := fun hw => hw β le_rfl (β + 1) (lt_add_one β) hsucc
  have hnr2 : ∀ y > β, ¬ R 2 β y := fun y hy => not_rowTwo_of_min1 hR (by decide) (by decide) hmin hy
  exact ⟨hβA, hkap, hmin, hopen, hstops, hcb, hsucc, hnhw, hnr2⟩

/-- For every epsilon number `β < nativeChainIndex 1`, both `muVal R β` and `lhVal β` stay
strictly below `nextEps β`, and the entire initial segment `[0, nextEps β)` is closed under
`componentEnd` and `nextOpenWall`. -/
theorem mu_wall_band_closed_of_eps_lt_nativeChainIndex_one
    {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ_lt : β < nativeChainIndex 1) (hep : (ω : O) ^ β = β) :
    muVal R β < nextEps β ∧
    lhVal β < nextEps β ∧
    ∀ {x : O}, x < nextEps β →
      ∃ hx_cb : x < coreBound,
        componentEnd hR hx_cb < nextEps β ∧ nextOpenWall hR hx_cb < nextEps β := by
  have hleast := nativeChainIndex_one_isLeast_mu hR
  have hβA : β < A := hβ_lt.trans hleast.1.1
  have hμ : muVal R β < nextEps β := muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one hR hβ_lt hep
  have hkap : kappaVal R β = β := kappa_fixed_of_eps_le_nativeChainIndex_one hR hβ_lt.le hep
  have hspec := nextEps_spec β
  have hlh : lhVal β < nextEps β :=
    wall_lt_eps_of_mu_lt_nextEps hR hβA hep hspec hμ hspec.2.1 (hkap.symm ▸ hspec.1)
  have hnext_le : nextEps β ≤ nativeChainIndex 1 :=
    nextEps_le hspec hβ_lt hleast.1.2.1
  have hnext_prof := stops_profile_of_eps_le_nativeChainIndex_one hR hnext_le hspec.2.1
  refine ⟨hμ, hlh, fun {x} hx => ?_⟩
  have hx_cb : x < coreBound := hx.trans hnext_prof.2.2.2.2.2.1
  have hnow_le : nextOpenWall hR hx_cb ≤ nextEps β :=
    nextOpenWall_le_of_min1 hR hx_cb hx hnext_prof.2.2.1
  have hnext_lim : IsSuccLimit (nextEps β) := eps_isSuccLimit hspec.2.1
  have hnow_lt : nextOpenWall hR hx_cb < nextEps β :=
    lt_of_le_of_ne hnow_le fun heq => by
      have hsucc : componentEnd hR hx_cb + 1 = nextEps β := heq
      have hlt : componentEnd hR hx_cb < nextEps β := hsucc ▸ lt_add_one _
      exact (hnext_lim.add_one_lt hlt).ne hsucc
  have hend_lt : componentEnd hR hx_cb < nextEps β :=
    (lt_add_one (componentEnd hR hx_cb)).trans hnow_lt
  exact ⟨hx_cb, hend_lt, hnow_lt⟩

end BelowFirstChainIndex

/-! ### 3. Unconditional instantiation through `φ(ω, 0, 0) = ϑ²₀(Ω₁² · ω)` -/

section TernaryVeblenStops

/-- `theta stdΩ 2 0 (Ω₁^2 * ω) = phiOmega00 ≤ nativeChainIndex 1`. -/
theorem theta_opow_two_mul_omega_le_nativeChainIndex_one :
    theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O)) ≤ nativeChainIndex 1 := by
  rw [theta_std_two_zero_opow_two_mul_omega]
  exact phiOmega00_le_valueIndex_chain2

/-- Every epsilon number `β ≤ phiOmega00` satisfies the full unconditional pure-`R₂`
`κ`-fixed / `OpenWall` / `Stops` profile. -/
theorem stops_profile_of_eps_le_phiOmega00 {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ : β ≤ phiOmega00) (hep : (ω : O) ^ β = β) :
    β < A ∧
    kappaVal R β = β ∧
    Min1 (R 1) β ∧
    OpenWall R β ∧
    Stops R β ∧
    β < coreBound ∧
    R 1 β (β + 1) ∧
    ¬ HardWall R β ∧
    ∀ y > β, ¬ R 2 β y :=
  stops_profile_of_eps_le_nativeChainIndex_one hR
    (hβ.trans phiOmega00_le_valueIndex_chain2) hep

/-- Every epsilon number `β < phiOmega00` has `muVal R β < nextEps β`, `lhVal β < nextEps β`,
and full `componentEnd`/`nextOpenWall` closure of `[0, nextEps β)`. -/
theorem mu_wall_band_closed_of_eps_lt_phiOmega00 {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ : β < phiOmega00) (hep : (ω : O) ^ β = β) :
    muVal R β < nextEps β ∧
    lhVal β < nextEps β ∧
    ∀ {x : O}, x < nextEps β →
      ∃ hx_cb : x < coreBound,
        componentEnd hR hx_cb < nextEps β ∧ nextOpenWall hR hx_cb < nextEps β :=
  mu_wall_band_closed_of_eps_lt_nativeChainIndex_one hR
    (hβ.trans_le phiOmega00_le_valueIndex_chain2) hep

/-- **Unconditional native `Stops` and `κ`-fixedness at `φ(ω, 0, 0) = ϑ²₀(Ω₁² · ω)`.** -/
theorem stops_phiOmega00 {R : Rows} (hR : presents (· ≤ 2) false R) :
    phiOmega00 < A ∧
    kappaVal R phiOmega00 = phiOmega00 ∧
    Min1 (R 1) phiOmega00 ∧
    OpenWall R phiOmega00 ∧
    Stops R phiOmega00 ∧
    phiOmega00 < coreBound ∧
    R 1 phiOmega00 (phiOmega00 + 1) ∧
    ¬ HardWall R phiOmega00 ∧
    ∀ y > phiOmega00, ¬ R 2 phiOmega00 y :=
  stops_profile_of_eps_le_phiOmega00 hR le_rfl omega0_opow_phiOmega00

/-- Wilken `ϑ²₀(Ω₁² · ω)` form of `stops_phiOmega00`. -/
theorem stops_theta_opow_two_mul_omega {R : Rows} (hR : presents (· ≤ 2) false R) :
    let θ := theta stdΩ 2 0 (Ω₁ ^ (2 : O) * (ω : O))
    θ < A ∧ kappaVal R θ = θ ∧ Min1 (R 1) θ ∧ OpenWall R θ ∧ Stops R θ ∧ θ < coreBound := by
  dsimp only
  rw [theta_std_two_zero_opow_two_mul_omega]
  have h := stops_phiOmega00 hR
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- For every `j : ℕ`, `φ(j + 1, 0, 0) = sec (j + 1) 0 = ϑ²₀(Ω₁² · (j + 1))` is unconditionally
a `κ`-fixed `OpenWall`/`Stops` point with `muVal`, `lhVal`, and `nextOpenWall` closed below
`nextEps`. -/
theorem stops_and_band_closed_sec_succ {R : Rows} (hR : presents (· ≤ 2) false R) (j : ℕ) :
    let α := sec (j + 1) 0
    kappaVal R α = α ∧ Min1 (R 1) α ∧ OpenWall R α ∧ Stops R α ∧ α < coreBound ∧
    muVal R α < nextEps α ∧ lhVal α < nextEps α := by
  have hlt : sec (j + 1) 0 < phiOmega00 := sec_lt_phiOmega00 (j + 1)
  have hep : (ω : O) ^ sec (j + 1) 0 = sec (j + 1) 0 := sec_succ_fix j
  have hp := stops_profile_of_eps_le_phiOmega00 hR hlt.le hep
  have hb := mu_wall_band_closed_of_eps_lt_phiOmega00 hR hlt hep
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hb.1, hb.2.1⟩

/-- Wilken `ϑ²₀(Ω₁² · (j + 1))` form of `stops_and_band_closed_sec_succ`. -/
theorem stops_and_band_closed_theta_opow_two_mul_nat
    {R : Rows} (hR : presents (· ≤ 2) false R) (j : ℕ) :
    let α := theta stdΩ 2 0 (Ω₁ ^ (2 : O) * ((j + 1 : ℕ) : O))
    kappaVal R α = α ∧ Min1 (R 1) α ∧ OpenWall R α ∧ Stops R α ∧ α < coreBound ∧
    muVal R α < nextEps α ∧ lhVal α < nextEps α := by
  dsimp only
  rw [theta_std_two_zero_opow_two_mul_nat j]
  exact stops_and_band_closed_sec_succ hR j

/-- Every ternary Veblen epsilon `tveb j a b ≤ phiOmega00` (`0 < j ∨ 0 < a`) is unconditionally
`κ`-fixed, `OpenWall`, and `Stops`. -/
theorem stops_tveb_of_le_phiOmega00 {R : Rows} (hR : presents (· ≤ 2) false R)
    {j : ℕ} {a b : O} (hpos : 0 < j ∨ (0 : O) < a) (hle : tveb j a b ≤ phiOmega00) :
    kappaVal R (tveb j a b) = tveb j a b ∧
    Min1 (R 1) (tveb j a b) ∧
    OpenWall R (tveb j a b) ∧
    Stops R (tveb j a b) ∧
    tveb j a b < coreBound := by
  have hp := stops_profile_of_eps_le_phiOmega00 hR hle (omega0_opow_tveb j hpos b)
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩

/-- Every base-`Ω₁` polynomial collapse `theta stdΩ 2 0 (poly l y)` in `[Ω₁, Ω₁² · ω)` with
coefficients `< phiOmega00` is unconditionally `κ`-fixed, `OpenWall`, `Stops`, with `muVal`
and `lhVal` below `nextEps`. -/
theorem stops_and_band_closed_theta_poly_below_opow_two_mul_omega
    {R : Rows} (hR : presents (· ≤ 2) false R)
    {l : List O} {y : O}
    (hl : ∀ c ∈ l, c < phiOmega00) (hy : y < phiOmega00)
    (hge : Ω₁ ≤ poly l y) (hlt : poly l y < Ω₁ ^ (2 : O) * (ω : O)) :
    let α := theta stdΩ 2 0 (poly l y)
    kappaVal R α = α ∧ Min1 (R 1) α ∧ OpenWall R α ∧ Stops R α ∧ α < coreBound ∧
    muVal R α < nextEps α ∧ lhVal α < nextEps α := by
  have hθ_lt : theta stdΩ 2 0 (poly l y) < phiOmega00 := theta_poly_lt_phiOmega00 hl hy hlt
  have hmem : C stdΩ 2 0 (poly l y) Ω₁ (poly l y) :=
    poly_mem_C Ω₁_pos le_rfl (fun c hc => (hl c hc).trans phiOmega00_lt_Ω₁) (hy.trans phiOmega00_lt_Ω₁)
  have hθ_lt_Ω₁ : theta stdΩ 2 0 (poly l y) < Ω₁ := hθ_lt.trans phiOmega00_lt_Ω₁
  have hep : (ω : O) ^ theta stdΩ 2 0 (poly l y) = theta stdΩ 2 0 (poly l y) := by
    apply le_antisymm _ (Ordinal.right_le_opow _ one_lt_omega0)
    have hnorm : Order.IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
    have hprin : IsPrincipal (· + ·) (theta stdΩ 2 0 (poly l y)) :=
      theta_principal (n := 2) (m := 0) (by omega) stdLadder (α := poly l y)
    have h1 : (1 : O) < theta stdΩ 2 0 (poly l y) := by
      have h0 : theta stdΩ 2 0 0 = 1 := theta_zero (by omega) stdLadder
      have hpos : (0 : O) < poly l y := Ω₁_pos.trans_le hge
      rw [← h0]
      exact theta_lt_theta (by omega) hpos hθ_lt_Ω₁
        (Hull.lowβ (zero_lt_one.trans_le
          (by simpa [stdΩ] using Omega_le_theta (by omega) stdLadder (α := poly l y))))
        (theta_std_two_zero_lt_Ω₁ (Hull.lowβ Ω₁_pos))
    have hlim : IsSuccLimit (theta stdΩ 2 0 (poly l y)) :=
      Ordinal.isSuccLimit_iff.2 ⟨(zero_lt_one.trans h1).ne', fun a ha =>
        ha.2 (Order.lt_succ a) (by rw [Order.succ_eq_add_one]; exact hprin ha.lt h1)⟩
    rw [hnorm.apply_of_isSuccLimit hlim]
    refine Ordinal.iSup_le fun ⟨r, hr⟩ => ?_
    have hr_lt_Ω₁ : r < Ω₁ := hr.trans hθ_lt_Ω₁
    have hpow_le : (ω : O) ^ r ≤ theta stdΩ 2 0 r := by
      simpa [poly, FiniteArityVeblen.V] using
        V_le_theta_poly (l := []) (x := r) (fun _ h => (List.not_mem_nil h).elim) hr_lt_Ω₁
    exact hpow_le.trans (theta_lt_theta (by omega) (hr_lt_Ω₁.trans_le hge) hθ_lt_Ω₁ (Hull.lowβ hr)
      (theta_std_two_zero_lt_Ω₁ (Hull.lowβ hr_lt_Ω₁))).le
  have hp := stops_profile_of_eps_le_phiOmega00 hR hθ_lt.le hep
  have hb := mu_wall_band_closed_of_eps_lt_phiOmega00 hR hθ_lt hep
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hb.1, hb.2.1⟩

end TernaryVeblenStops

/-! ### 4. Exact unconditional evaluation of `svoWall 0 = ε₀` and `svoWall 1 = Γ₀` -/

section ExactSvoWalls

/-- Exact unconditional evaluation of `svoWall 0`: `svoWall 0 = svoStep 0 = ϑ²₀(Ω₁) = ε₀`. -/
theorem svoWall_zero_eq_eps0 :
    svoWall 0 = svoStep 0 ∧ svoWall 0 = theta stdΩ 2 0 (Ω₁ ^ (1 : O)) := by
  have hstep : svoStep 0 < phiOmega00 := by
    have h01 : svoStep 0 < svoStep 1 := HeightStopsUniformLower.svoStep_strictMono (by decide)
    have h1 : svoStep 1 = sec 1 0 := by
      rw [← theta_std_two_zero_opow_nat 1, show ((1 + 1 : ℕ) : O) = 2 by norm_num,
        ← mul_one (Ω₁ ^ (2 : O)), show (1 : O) = ((0 + 1 : ℕ) : O) by norm_num,
        theta_std_two_zero_opow_two_mul_nat 0]
    exact h01.trans (h1 ▸ sec_lt_phiOmega00 1)
  have hep : (ω : O) ^ svoStep 0 = svoStep 0 :=
    base_fixes F_normal F_pos zero_lt_one [] 0
  have hkap : kappaVal rows (svoStep 0) = svoStep 0 :=
    (stops_profile_of_eps_le_phiOmega00 hR0 hstep.le hep).2.1
  have hw0 : svoWall 0 = svoStep 0 := by rw [svoWall_eq 0, hkap]
  refine ⟨hw0, ?_⟩
  rw [hw0, ← theta_std_two_zero_opow_nat 0]
  norm_num

/-- Exact unconditional evaluation of `svoWall 1`: `svoWall 1 = svoStep 1 = Γ₀ = ϑ²₀(Ω₁²)`. -/
theorem svoWall_one_eq_gamma0 :
    svoWall 1 = svoStep 1 ∧
    svoWall 1 = (Γ₀ : O) ∧
    svoWall 1 = theta stdΩ 2 0 (Ω₁ ^ (2 : O)) := by
  have hθ : theta stdΩ 2 0 (Ω₁ ^ (2 : O)) = sec 1 0 := by
    have h := theta_std_two_zero_opow_two_mul_nat 0
    simpa using h
  have hstep1 : svoStep 1 = sec 1 0 := by
    rw [← theta_std_two_zero_opow_nat 1, show ((1 + 1 : ℕ) : O) = 2 by norm_num, hθ]
  have hγ : (Γ₀ : O) = sec 1 0 := by rw [sec_one_eq_gamma]
  have hkap : kappaVal rows (sec 1 0) = sec 1 0 :=
    (stops_and_band_closed_sec_succ hR0 0).1
  have hw1 : svoWall 1 = sec 1 0 := by rw [svoWall_eq 1, hstep1, hkap]
  exact ⟨hw1.trans hstep1.symm, hw1.trans hγ.symm, hw1.trans hθ.symm⟩

/-- Full unconditional `Stops` and epsilon-band closure at `Γ₀ = ϑ²₀(Ω₁²)`. -/
theorem stops_and_band_closed_gamma0 {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R (Γ₀ : O) = (Γ₀ : O) ∧
    Min1 (R 1) (Γ₀ : O) ∧
    OpenWall R (Γ₀ : O) ∧
    Stops R (Γ₀ : O) ∧
    (Γ₀ : O) < coreBound ∧
    muVal R (Γ₀ : O) < nextEps (Γ₀ : O) ∧
    lhVal (Γ₀ : O) < nextEps (Γ₀ : O) := by
  have hγ : (Γ₀ : O) = sec 1 0 := by rw [sec_one_eq_gamma]
  rw [hγ]
  exact stops_and_band_closed_sec_succ hR 0

end ExactSvoWalls

/-! ### 5. `< ε₀` sanity checks via `R1Calculator` (`by decide`) -/

section R1SanityChecks

open R1Calculator

private def nZero : NONote := ⟨.zero, by decide⟩
private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.1 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd nOne.1 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.1 1 .zero, by decide⟩
private def nOmegaSqPlus1 : NONote := ⟨.oadd nTwo.1 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaMul2 : NONote := ⟨.oadd nOne.1 2 .zero, by decide⟩
private def nOmegaMul2Plus1 : NONote := ⟨.oadd nOne.1 2 (.oadd .zero 1 .zero), by decide⟩

theorem r1_check_endpoint_zero : endpoint nZero.val = nZero.val := by decide
theorem r1_check_endpoint_one : endpoint nOne.val = nOne.val := by decide
theorem r1_check_endpoint_omega : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1_check_endpoint_omegaMul2 : endpoint nOmegaMul2.val = nOmegaMul2Plus1.val := by decide
theorem r1_check_interval_omega_omegaPlus1 : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1_check_interval_omega_omegaSq : intervalCheck nOmega nOmegaSq = false := by decide
theorem r1_check_interval_omegaSq_plus1 :
    intervalCheck nOmegaSq nOmegaSqPlus1 = true := by decide

end R1SanityChecks

end LogicUnity.CrossRepo.HeightStopsTernaryVeblen

#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.theta_std_two_zero_opow_two_mul_nat
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.theta_poly_lt_phiOmega00
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.theta_std_two_zero_opow_two_mul_omega
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.stops_profile_of_eps_le_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.mu_wall_band_closed_of_eps_lt_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.theta_opow_two_mul_omega_le_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.stops_profile_of_eps_le_phiOmega00
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.mu_wall_band_closed_of_eps_lt_phiOmega00
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.stops_phiOmega00
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.stops_theta_opow_two_mul_omega
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.stops_and_band_closed_sec_succ
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.stops_and_band_closed_theta_opow_two_mul_nat
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.stops_tveb_of_le_phiOmega00
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.stops_and_band_closed_theta_poly_below_opow_two_mul_omega
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.svoWall_zero_eq_eps0
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.svoWall_one_eq_gamma0
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.stops_and_band_closed_gamma0
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.r1_check_endpoint_omegaMul2
#print axioms LogicUnity.CrossRepo.HeightStopsTernaryVeblen.r1_check_interval_omegaSq_plus1
