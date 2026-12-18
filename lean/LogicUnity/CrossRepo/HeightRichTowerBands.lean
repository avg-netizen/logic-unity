import LogicUnity.CrossRepo.DotWilkenHeightRichTowerCandidates
import LogicUnity.CrossRepo.DotWilkenHeightUniformChainIndex
import LogicUnity.CrossRepo.DotWilkenHeightWilkenFixed
import LogicUnity.CrossRepo.HeightTowerLocChains
import LogicUnity.CrossRepo.HeightThetaSvo
import LogicUnity.CrossRepo.HeightChainReachUpsilon
import LogicUnity.CrossRepo.RoadmapHeight
import R1Calculator

/-!
# HEIGHT (`Rich` direction): Exact Tower-Band Localization of `muTowerReference`, `(n + 1)`-Vertex Prefix Reduction, and Uniform `ϑ²₀(Ω₁^(d+1))` Lower Alignment

Advances Queue 1 of `ROADMAP.md` (**HEIGHT**, `Rich` direction:
`coreBound ≤ Wilken2021.oneInf stdΩ` via `RoadmapHeight.Rich R (oneInf stdΩ)`):

1. **Exact `alphaPlus` tower-band geometry and trivial localization (`locLen = 1`, `eval [·] = ·`):**
   - `nest_one_add_one_lt_succ`: `nest stdΩ (n + 1) 1 + 1 < nest stdΩ (n + 2) 1`.
   - `alphaPlus_towerID_eq`, `towerID_lt_alphaPlus_towerID`, `alphaPlus_towerID_lt_succ`:
     `towerID n < alphaPlus stdΩ (towerID n) < towerID (n + 1) < oneInf stdΩ`.
   - `isEps_alphaPlus_towerID`, `locLen_alphaPlus_towerID_eq_one`,
     `wilken_kappa_fixed_alphaPlus_towerID`: every `alphaPlus stdΩ (towerID n)` is an
     epsilon number of localization length `1`, fixed by Wilken's `paperGlobalPrincipal`.
   - `tsExt_towerID`, `eval_singleton_towerID`, `tsExt_alphaPlus_towerID`,
     `eval_singleton_alphaPlus_towerID`: both `towerID n` and `alphaPlus stdΩ (towerID n)`
     have singleton tracking sequences and satisfy `eval [x] = x`.

2. **Exact band localization of `muTowerReference 1 (n + 1)` and `(n + 1)`-vertex family:**
   - `muTowerReference_take_one`, `eval_muTowerReference_take_one`:
     `(muTowerReference 1 (n + 1)).take 1 = [towerID n]` and
     `eval ((muTowerReference 1 (n + 1)).take 1) = towerID n`.
   - `eval_muTowerReference_take_in_band`: for every `n : ℕ` and `1 ≤ k ≤ n + 1`,
     `towerID n ≤ eval ((muTowerReference 1 (n + 1)).take k) < alphaPlus stdΩ (towerID n) < towerID (n + 1)`
     (sharpening `DotWilkenHeightRichTowerCandidates.tower_row_prefix_lt_W` from `< oneInf stdΩ`
     to exact disjoint bands `[towerID n, alphaPlus stdΩ (towerID n)) ⊂ [towerID n, towerID (n + 1))`).
   - `wilken_tower_band_vertices`: `n + 1` strictly increasing principal vertices in
     `[towerID n, alphaPlus stdΩ (towerID n))` starting at `towerID n`.
   - `tower_band_disjoint`: bands for `n < m` are strictly separated.

3. **Level-by-level `chainValue (d + 2)` upper-bound reduction for `HEIGHT (Rich)`:**
   - `TowerBandPrefixSteps R d`: the `d + 1` adjacent `R 2` steps along `muTowerReference 1 (d + 2)`.
   - `chainValue_lt_alphaPlus_of_band_steps`: `TowerBandPrefixSteps R d` implies
     `chainValue (d + 2) ≤ eval (muTowerReference 1 (d + 2)) < alphaPlus stdΩ (towerID (d + 1)) < towerID (d + 2)`.
   - `chainValue_three_lt_alphaPlus_towerID_two_of_two_steps`: isolates the first open level
     `chainValue 3 < alphaPlus stdΩ (towerID 2) < towerID 3` to two explicit `R 2` edges on
     `muTowerReference 1 3`.
   - `rich_oneInf_of_cofinal_band_steps`: cofinal `TowerBandPrefixSteps R N` implies
     `Rich R (oneInf stdΩ)` and `coreBound ≤ oneInf stdΩ`.
   *(Conditional on native `R 2` steps; `Rich R (oneInf stdΩ)` and `chainValue 3 < oneInf stdΩ` remain open.)*

4. **Uniform `ϑ²₀(Ω₁^(d+1))` lower-bound alignment on `nativeChainIndex d` and `chainValue (d + 2)`:**
   - `theta_opow_nat_le_nativeChainIndex`: `∀ d, theta stdΩ 2 0 (stdΩ 1 ^ ((d : O) + 1)) ≤ nativeChainIndex d`.
   - `theta_opow_nat_lt_chainValue`: `∀ d, theta stdΩ 2 0 (stdΩ 1 ^ ((d : O) + 1)) < chainValue (d + 2)`.
   - `theta_opow_nat_lt_towerID_one`: `∀ d, theta stdΩ 2 0 (stdΩ 1 ^ ((d : O) + 1)) < towerID 1`.
   - `theta_opow_omega_le_answer_le_coreBound`: `theta stdΩ 2 0 (stdΩ 1 ^ ω) = smallVeblenOrdinal ≤ A ≤ coreBound`
     and `smallVeblenOrdinal < towerID 1 < oneInf stdΩ`.

5. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightRichTowerBands

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 Set
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth (paperGlobalPrincipal)
open LogicUnity.CrossRepo.Wilken2021W89PrincipalGridRecognition (tracking_prefix_ts)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A)
open LogicUnity.CrossRepo.DotWilkenHeight (towerID nativeChainIndex towerID_eq_thetaSup
  towerID_lt_W iSup_towerID)
open LogicUnity.CrossRepo.DotWilkenHeightTowerDescent (muTowerReference muTowerReference_length
  muTowerReference_valid nest_epsilon_generic prepend_mu_reference)
open LogicUnity.CrossRepo.DotWilkenHeightWilkenFixed (wilken_kappa_fixed_of_locLen_one)
open LogicUnity.CrossRepo.HeightTowerLocChains (Omega_le_nest nest_isPrincipal
  nest_lt_thetaLimSup thetaSup_eq_thetaLim_nest thetaSup_lt_oneInf thetaSup_isTheta0
  arg0_thetaSup isEps_thetaSup not_sub_nest_of_lt_Omega_one one_lt_thetaSup
  locLen_thetaSup_eq_one)
open LogicUnity.CrossRepo.HeightThetaSvo (theta_std_two_zero_opow_nat
  theta_std_two_zero_opow_omega svo_lt_bigTheta_std_two_three_zero
  bigTheta_std_two_three_zero_lt_thetaSup)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal (svoStep_le_valueIndex_chain
  svoStep_lt_chainValue smallVeblenOrdinal_le_canonicalAnswer)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainCode chainCode_size chainCode_pattern
  chainValue chainCanon chainValue_spec)
open LogicUnity.CrossRepo.RnCodedMinima (codeValue_valueIs codeValue_eq_canonical)
open LogicUnity.CrossRepo.RnRow1Exactness
open LogicUnity.CrossRepo.RnSerialCalibration (rows2_rows1)
open LogicUnity.CrossRepo.RoadmapHeight (Rich rich_iff)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open LogicUnity.CrossRepo.FiniteArityVeblen (svoStep svo_eq_iSup V_lt_svo)
open scoped Ordinal

local notation "Ω₁" => stdΩ 1

/-! ### 1. Exact `alphaPlus` tower-band geometry and trivial localization -/

section AlphaPlusBands

/-- `nest stdΩ (n + 1) 1 < nest stdΩ (n + 2) 1` for every `n : ℕ`. -/
theorem nest_one_lt_succ (n : ℕ) : nest stdΩ (n + 1) 1 < nest stdΩ (n + 2) 1 := by
  have h1 : nest stdΩ (n + 1) 1 = bigTheta stdΩ (n + 2) 1 1 := nest_eq stdLadder (by omega)
  have h2 : nest stdΩ (n + 2) 1 = thetaSup stdΩ (n + 2) 1 :=
    (thetaSup_eq_nest stdLadder (by omega)).symm
  rw [h1, h2]
  exact lt_thetaSup stdLadder (by omega) 1

/-- `nest stdΩ (n + 1) 1 + 1 < nest stdΩ (n + 2) 1` for every `n : ℕ`. -/
theorem nest_one_add_one_lt_succ (n : ℕ) : nest stdΩ (n + 1) 1 + 1 < nest stdΩ (n + 2) 1 := by
  have hlt : nest stdΩ (n + 1) 1 < nest stdΩ (n + 2) 1 := nest_one_lt_succ n
  have hep : IsEps (nest stdΩ (n + 2) 1) := (nest_epsilon_generic stdLadder (by omega)).1
  have hpos : (0 : O) < nest stdΩ (n + 2) 1 := (stdLadder.pos 1).trans_le Omega_le_nest
  have hlim : Order.IsSuccLimit (nest stdΩ (n + 2) 1) := by
    rw [← hep]
    exact isSuccLimit_opow_left isSuccLimit_omega0 hpos.ne'
  exact hlim.add_one_lt hlt

/-- `nest stdΩ (n + 1) 1 + 1 < thetaLimSup stdΩ 1`. -/
theorem nest_one_add_one_lt_thetaLimSup (n : ℕ) :
    nest stdΩ (n + 1) 1 + 1 < thetaLimSup stdΩ 1 :=
  (nest_one_add_one_lt_succ n).trans (nest_lt_thetaLimSup (by omega))

/-- Explicit `thetaLim` formula for `alphaPlus stdΩ (towerID n)`. -/
theorem alphaPlus_towerID_eq (n : ℕ) :
    alphaPlus stdΩ (towerID n) = thetaLim stdΩ 0 (nest stdΩ (n + 1) 1 + 1) := by
  unfold alphaPlus
  rw [towerID_eq_thetaSup, arg0_thetaSup]

/-- `towerID n < alphaPlus stdΩ (towerID n)` for every `n : ℕ`. -/
theorem towerID_lt_alphaPlus_towerID (n : ℕ) :
    towerID n < alphaPlus stdΩ (towerID n) := by
  rw [towerID_eq_thetaSup]
  exact (lt_alphaPlus stdLadder (thetaSup_isTheta0 n)).1

/-- `alphaPlus stdΩ (towerID n) < towerID (n + 1)` for every `n : ℕ`. -/
theorem alphaPlus_towerID_lt_succ (n : ℕ) :
    alphaPlus stdΩ (towerID n) < towerID (n + 1) := by
  rw [alphaPlus_towerID_eq, towerID_eq_thetaSup, thetaSup_eq_thetaLim_nest]
  refine (thetaLim_lt_thetaLim_iff stdLadder (nest_one_add_one_lt_thetaLimSup n)
    (nest_lt_thetaLimSup (by omega))).2 (Or.inl ⟨nest_one_add_one_lt_succ n, ?_⟩)
  have hT_nest : TLim stdΩ 1 (nest stdΩ (n + 1) 1) := by
    have hspec : TLim stdΩ 0 (nest stdΩ (n + 1) 1) := by
      simpa [arg0_thetaSup] using ((thetaSup_isTheta0 n).spec stdLadder).2.1
    exact TLim_mono stdLadder hspec 1 (by decide)
  have hT_one : TLim stdΩ 1 1 :=
    .lowΩ (one_lt_omega0.trans (omega0_lt_Omega_succ stdLadder))
  have hstar_add : starLim stdΩ 0 (nest stdΩ (n + 1) 1 + 1) ≤
      max (starLim stdΩ 0 (nest stdΩ (n + 1) 1)) (starLim stdΩ 0 1) :=
    starLim_add_le stdLadder hT_nest hT_one
  have h1 : starLim stdΩ 0 (nest stdΩ (n + 1) 1) < thetaLim stdΩ 0 (nest stdΩ (n + 2) 1) := by
    have hs := starLim_lt_thetaLim stdLadder (m := 0) (nest_lt_thetaLimSup (n := n + 1) (m := 1) (by omega))
    rw [← thetaSup_eq_thetaLim_nest n] at hs
    rw [← thetaSup_eq_thetaLim_nest (n + 1)]
    exact hs.trans (thetaSup_lt_succ stdLadder (Nat.succ_pos n))
  have h2 : starLim stdΩ 0 1 < thetaLim stdΩ 0 (nest stdΩ (n + 2) 1) := by
    have hs1 : starLim stdΩ 0 1 ≤ 1 :=
      starLim_le_self stdLadder hT_one (one_lt_omega0.trans (omega0_lt_Omega_succ stdLadder))
    rw [← thetaSup_eq_thetaLim_nest (n + 1)]
    exact hs1.trans_lt (one_lt_thetaSup (n + 1))
  exact hstar_add.trans_lt (max_lt h1 h2)

/-- `alphaPlus stdΩ (towerID n) < oneInf stdΩ`. -/
theorem alphaPlus_towerID_lt_oneInf (n : ℕ) :
    alphaPlus stdΩ (towerID n) < oneInf stdΩ :=
  (alphaPlus_towerID_lt_succ n).trans (towerID_lt_W (n + 1))

/-- Every `alphaPlus stdΩ (towerID n)` is an epsilon number (`ω ^ x = x`). -/
theorem isEps_alphaPlus_towerID (n : ℕ) : IsEps (alphaPlus stdΩ (towerID n)) := by
  rw [alphaPlus_towerID_eq]
  have hge : Ω₁ ≤ nest stdΩ (n + 1) 1 + 1 :=
    Omega_le_nest.trans le_self_add
  exact ((thetaLim_epsilon_iff stdLadder (nest_one_add_one_lt_thetaLimSup n)).2 hge).1

/-- Every `alphaPlus stdΩ (towerID n)` is a `thetaLim`-principal ordinal below `Ω₁`. -/
theorem alphaPlus_towerID_isTheta0 (n : ℕ) : IsTheta0 stdΩ (alphaPlus stdΩ (towerID n)) := by
  have hlt1 : alphaPlus stdΩ (towerID n) < Ω₁ :=
    (alphaPlus_towerID_lt_oneInf n).trans (oneInf_lt stdLadder)
  have hT : TLim stdΩ 0 (alphaPlus stdΩ (towerID n)) :=
    (TLim_zero_iff_lt_oneInf stdLadder hlt1).2 (alphaPlus_towerID_lt_oneInf n)
  have hP : IsPrincipal (· + ·) (alphaPlus stdΩ (towerID n)) :=
    principal_of_eps (isEps_alphaPlus_towerID n)
  have hge : stdΩ 0 ≤ alphaPlus stdΩ (towerID n) :=
    (stdΩ_zero ▸ (one_lt_of_eps (isEps_alphaPlus_towerID n)).le)
  exact ⟨hT, hP, hge, hlt1⟩

/-- Helper: no ordinal in `(0, Ω₁)` is a `Sub stdΩ 0`-subterm of `0`. -/
private theorem not_sub_zero_pos {γ : O} (hγ : 0 < γ) : ¬ Sub stdΩ 0 γ 0 := by
  intro h
  have hle : ∀ x, Sub stdΩ 0 γ x → x = 0 → γ ≤ 0 := by
    intro x hs
    induction hs with
    | refl => intro hx; exact hx.le
    | summand he _ _ _ =>
      intro hx
      subst hx
      exact absurd (summand_le he) (not_le.2 (Ordinal.opow_pos _ omega0_pos))
    | app _ _ _ _ =>
      intro hx
      exact absurd hx (thetaLim_pos stdLadder _ _).ne'
  exact hγ.not_ge (hle 0 h rfl)

/-- Helper: no ordinal `γ > 1` is a `Sub stdΩ 0`-subterm of `1`. -/
private theorem not_sub_one_of_one_lt {γ : O} (hγ : 1 < γ) : ¬ Sub stdΩ 0 γ 1 := by
  intro h
  have h1 : thetaLim stdΩ 0 0 = 1 := (thetaLim_zero stdLadder 0).trans stdΩ_zero
  rw [← h1] at h
  have h0dom : (0 : O) < thetaLimSup stdΩ 1 :=
    (stdLadder.pos 1).trans (Omega_lt_thetaLimSup stdLadder 0)
  rcases Sub.app_cases stdLadder h h0dom with rfl | ⟨_, hs0⟩
  · exact hγ.ne h1.symm
  · exact not_sub_zero_pos (zero_lt_one.trans hγ) hs0

/-- Every `alphaPlus stdΩ (towerID n)` has Wilken localization length `1`. -/
theorem locLen_alphaPlus_towerID_eq_one (n : ℕ) :
    locLen stdΩ (alphaPlus stdΩ (towerID n)) = 1 := by
  set b := alphaPlus stdΩ (towerID n) with hb_def
  have hT0 : IsTheta0 stdΩ b := alphaPlus_towerID_isTheta0 n
  have hb1 : (1 : O) < b := one_lt_of_eps (isEps_alphaPlus_towerID n)
  have hL0 : loc stdΩ b 0 < b := by rw [loc_zero, stdΩ_zero]; exact hb1
  have hL1 : loc stdΩ b 1 = b := by
    rw [loc_succ_of_lt hL0]
    obtain ⟨⟨hsub, _, _, hlt1⟩, hgt, _⟩ := locNext_spec stdLadder hT0 hL0
    have hgt1 : (1 : O) < locNext stdΩ b (loc stdΩ b 0) := by
      simpa [loc_zero, stdΩ_zero] using hgt
    have hsub' : Sub stdΩ 0 (locNext stdΩ b (loc stdΩ b 0))
        (thetaLim stdΩ 0 (nest stdΩ (n + 1) 1 + 1)) := by
      simpa only [hb_def, alphaPlus_towerID_eq] using hsub
    rcases Sub.app_cases stdLadder hsub' (nest_one_add_one_lt_thetaLimSup n) with heq | ⟨_, hs'⟩
    · exact heq.trans (alphaPlus_towerID_eq n).symm
    · exfalso
      rcases Sub.add_cases stdLadder hs' with heq | hs1 | hs2
      · have hge : Ω₁ ≤ nest stdΩ (n + 1) 1 + 1 := Omega_le_nest.trans le_self_add
        exact hlt1.not_ge (heq ▸ hge)
      · exact not_sub_nest_of_lt_Omega_one (by omega) (by omega)
          (zero_lt_one.trans hgt1) hlt1 hs1
      · exact not_sub_one_of_one_lt hgt1 hs2
  have hle : locLen stdΩ b ≤ 1 := Nat.sInf_le hL1
  have hne : locLen stdΩ b ≠ 0 := by
    intro h0
    have hloc := loc_locLen stdLadder hT0
    rw [h0] at hloc
    exact hL0.ne hloc
  omega

/-- Generic singleton tracking-sequence and evaluation lemma for any `locLen = 1` epsilon
number below `oneInf stdΩ`. -/
theorem tsExt_and_eval_of_locLen_one {a : O}
    (ep : IsEps a) (hi : a < oneInf stdΩ) (loc : locLen stdΩ a = 1) :
    tsExt a = [a] ∧ eval [a] = a := by
  have lo := one_lt_of_eps ep
  have I : a < infOp 1 := infOp_one.symm ▸ hi
  have sg : upsilonSeg a = (0, 0) := upsilonSeg_eq_zero_iff.2 (hi.trans_eq upsilon_one_eq.symm)
  have ts : tsBase 1 a = [a] := by
    rw [tsBase_mult (.inl rfl) (epsMult₁₉ ep) lo I, tsMult]
    have ix : tsIndex 1 a = 0 := by
      unfold tsIndex
      rw [baseΩ_one, loc]
      simp [Nat.findGreatest]
    exact dif_neg (by simp [ix])
  have tx : tsExt a = [a] := by
    unfold tsExt
    rw [sg]
    simpa [upsilon_zero, tsBase] using ts
  have ev := (Wilken2021W25Evaluator.repaired_thm336).2.2.1 a (epsP₁₉ ep)
  change eval (tsExt a) = a at ev
  rw [tx] at ev
  exact ⟨tx, ev⟩

theorem tsExt_towerID (n : ℕ) : tsExt (towerID n) = [towerID n] := by
  rw [towerID_eq_thetaSup]
  exact (tsExt_and_eval_of_locLen_one (isEps_thetaSup n) (thetaSup_lt_oneInf n)
    (locLen_thetaSup_eq_one n)).1

theorem eval_singleton_towerID (n : ℕ) : eval [towerID n] = towerID n := by
  rw [towerID_eq_thetaSup]
  exact (tsExt_and_eval_of_locLen_one (isEps_thetaSup n) (thetaSup_lt_oneInf n)
    (locLen_thetaSup_eq_one n)).2

theorem tsExt_alphaPlus_towerID (n : ℕ) :
    tsExt (alphaPlus stdΩ (towerID n)) = [alphaPlus stdΩ (towerID n)] :=
  (tsExt_and_eval_of_locLen_one (isEps_alphaPlus_towerID n) (alphaPlus_towerID_lt_oneInf n)
    (locLen_alphaPlus_towerID_eq_one n)).1

theorem eval_singleton_alphaPlus_towerID (n : ℕ) :
    eval [alphaPlus stdΩ (towerID n)] = alphaPlus stdΩ (towerID n) :=
  (tsExt_and_eval_of_locLen_one (isEps_alphaPlus_towerID n) (alphaPlus_towerID_lt_oneInf n)
    (locLen_alphaPlus_towerID_eq_one n)).2

theorem wilken_kappa_fixed_alphaPlus_towerID (n : ℕ) :
    paperGlobalPrincipal (alphaPlus stdΩ (towerID n)) = alphaPlus stdΩ (towerID n) :=
  wilken_kappa_fixed_of_locLen_one (isEps_alphaPlus_towerID n) (alphaPlus_towerID_lt_oneInf n)
    (locLen_alphaPlus_towerID_eq_one n)

end AlphaPlusBands

/-! ### 2. Exact band localization of `muTowerReference 1 (n + 1)` and `(n + 1)`-vertex family -/

section TowerBandLocalization

private theorem muTowerReference_isLamTS (n : ℕ) :
    IsLamTS 0 (muTowerReference 1 (n + 1)) := by
  obtain ⟨z, R⟩ := muTowerReference_valid 1 (.inl rfl) n
  have RS : IsLamRS 0 (muTowerReference 1 (n + 1)) := by
    refine ⟨.inl rfl, 0, muTowerReference 1 (n + 1), by simp [segPrefix], .inr ⟨z, ?_⟩⟩
    simpa [upsilon_zero] using R
  exact lamRS_to_TS RS R.ne_nil

/-- The head of `muTowerReference 1 (n + 1)` is `towerID n = thetaSup stdΩ (n + 1) 0`. -/
theorem muTowerReference_head (n : ℕ) :
    (muTowerReference 1 (n + 1)).head? = some (towerID n) := by
  rw [muTowerReference, List.head?_cons, baseΩ_one, towerID_eq_thetaSup,
    thetaSup_eq_nest stdLadder (Nat.succ_pos n)]

/-- The length-1 prefix of `muTowerReference 1 (n + 1)` is `[towerID n]`. -/
theorem muTowerReference_take_one (n : ℕ) :
    (muTowerReference 1 (n + 1)).take 1 = [towerID n] := by
  rw [muTowerReference, List.take_succ_cons, List.take_zero, baseΩ_one, towerID_eq_thetaSup,
    thetaSup_eq_nest stdLadder (Nat.succ_pos n)]

/-- Evaluating the length-1 prefix of `muTowerReference 1 (n + 1)` recovers `towerID n`. -/
theorem eval_muTowerReference_take_one (n : ℕ) :
    eval ((muTowerReference 1 (n + 1)).take 1) = towerID n := by
  rw [muTowerReference_take_one, eval_singleton_towerID]

/-- Every non-empty prefix of `muTowerReference 1 (n + 1)` lies in the exact band
`[towerID n, alphaPlus stdΩ (towerID n)) ⊂ [towerID n, towerID (n + 1))`. -/
theorem eval_muTowerReference_take_in_band (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    let s := muTowerReference 1 (n + 1)
    IsLamTS 0 (s.take k) ∧
    towerID n ≤ eval (s.take k) ∧
    eval (s.take k) < alphaPlus stdΩ (towerID n) ∧
    eval (s.take k) < towerID (n + 1) ∧
    IsAddPrincipal (eval (s.take k)) ∧
    tsExt (eval (s.take k)) = s.take k := by
  let s := muTowerReference 1 (n + 1)
  have hlen : s.length = n + 1 := muTowerReference_length 1 (n + 1)
  have hTS : IsLamTS 0 s := muTowerReference_isLamTS n
  have hkTS : IsLamTS 0 (s.take k) := tracking_prefix_ts hTS (by omega) (by rw [hlen]; exact hkn)
  have h1TS : IsLamTS 0 (s.take 1) := tracking_prefix_ts hTS (by decide) (by rw [hlen]; omega)
  have hge : towerID n ≤ eval (s.take k) := by
    rw [← eval_muTowerReference_take_one n]
    rcases hk1.eq_or_lt with rfl | hgt
    · exact le_rfl
    · let xs := s.take k
      let p := xs.take 1
      let d := xs.drop 1
      have hEd : p ++ d = xs := List.take_append_drop 1 xs
      have hEp : p = s.take 1 := by simp [p, xs, List.take_take, Nat.min_eq_left hk1]
      have hdn : d ≠ [] := by
        apply List.ne_nil_of_length_pos
        rw [List.length_drop, List.length_take, min_eq_left (by rw [hlen]; exact hkn)]
        omega
      have hlex : SeqLexLT (s.take 1) xs := by
        rw [← hEp, ← hEd]
        exact SeqLexLT.of_prefix p hdn
      exact (((Wilken2021W25Evaluator.repaired_thm336).2.2.2.1 _ _ ⟨0, h1TS⟩ ⟨0, hkTS⟩).1 hlex).le
  have hlt_ap : eval (s.take k) < alphaPlus stdΩ (towerID n) := by
    have hapExt : IsExtTS [alphaPlus stdΩ (towerID n)] := by
      rw [← tsExt_alphaPlus_towerID n]
      exact tsExt_mem_ExtTS (epsP₁₉ (isEps_alphaPlus_towerID n))
    have hlex : SeqLexLT (s.take k) [alphaPlus stdΩ (towerID n)] := by
      have hcons : ∃ tl, s.take k = towerID n :: tl := by
        cases k with
        | zero => omega
        | succ k' =>
          refine ⟨(muTowerReference (towerID n) n).take k', ?_⟩
          simp only [s, muTowerReference, List.take_succ_cons, baseΩ_one,
            towerID_eq_thetaSup, thetaSup_eq_nest stdLadder (Nat.succ_pos n)]
      obtain ⟨tl, htl⟩ := hcons
      rw [htl]
      exact List.Lex.rel (towerID_lt_alphaPlus_towerID n)
    have hlt : eval (s.take k) < eval [alphaPlus stdΩ (towerID n)] :=
      ((Wilken2021W25Evaluator.repaired_thm336).2.2.2.1 _ _ ⟨0, hkTS⟩ hapExt).1 hlex
    rwa [eval_singleton_alphaPlus_towerID n] at hlt
  have hlt_next : eval (s.take k) < towerID (n + 1) :=
    hlt_ap.trans (alphaPlus_towerID_lt_succ n)
  have hP : IsAddPrincipal (eval (s.take k)) := Wilken2021W25Evaluator.evalO_isAddPrincipal _
  have hts : tsExt (eval (s.take k)) = s.take k :=
    (Wilken2021W25Evaluator.repaired_thm336).2.1 _ ⟨0, hkTS⟩
  exact ⟨hkTS, hge, hlt_ap, hlt_next, hP, hts⟩

/-- Strict lower bound `towerID n < eval (s.take k)` whenever `2 ≤ k ≤ n + 1`. -/
theorem eval_muTowerReference_take_strict_of_two_le (n : ℕ) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) :
    towerID n < eval ((muTowerReference 1 (n + 1)).take k) := by
  let s := muTowerReference 1 (n + 1)
  have hlen : s.length = n + 1 := muTowerReference_length 1 (n + 1)
  have hTS : IsLamTS 0 s := muTowerReference_isLamTS n
  have h1TS : IsLamTS 0 (s.take 1) := tracking_prefix_ts hTS (by decide) (by rw [hlen]; omega)
  have hkTS : IsLamTS 0 (s.take k) := tracking_prefix_ts hTS (by omega) (by rw [hlen]; exact hkn)
  rw [← eval_muTowerReference_take_one n]
  let xs := s.take k
  let p := xs.take 1
  let d := xs.drop 1
  have hEd : p ++ d = xs := List.take_append_drop 1 xs
  have hEp : p = s.take 1 := by simp [p, xs, List.take_take, Nat.min_eq_left (by omega : 1 ≤ k)]
  have hdn : d ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [List.length_drop, List.length_take, min_eq_left (by rw [hlen]; exact hkn)]
    omega
  have hlex : SeqLexLT (s.take 1) xs := by
    rw [← hEp, ← hEd]
    exact SeqLexLT.of_prefix p hdn
  exact ((Wilken2021W25Evaluator.repaired_thm336).2.2.2.1 _ _ ⟨0, h1TS⟩ ⟨0, hkTS⟩).1 hlex

/-- Sharpened `(n + 1)`-vertex Wilken tower family in `[towerID n, alphaPlus stdΩ (towerID n))`,
improving `wilken_tower_candidate_vertices` from `n` vertices below `oneInf stdΩ` to `n + 1`
vertices starting at `towerID n` inside the single band `[towerID n, alphaPlus stdΩ (towerID n))`. -/
theorem wilken_tower_band_vertices (n : ℕ) :
    let s := muTowerReference 1 (n + 1)
    let f : Fin (n + 1) → O := fun i => eval (s.take (i.val + 1))
    s.length = n + 1 ∧
    StrictMono f ∧
    f ⟨0, Nat.zero_lt_succ n⟩ = towerID n ∧
    (∀ i : Fin (n + 1),
      towerID n ≤ f i ∧
      f i < alphaPlus stdΩ (towerID n) ∧
      f i < towerID (n + 1) ∧
      IsAddPrincipal (f i) ∧
      tsExt (f i) = s.take (i.val + 1)) := by
  let s := muTowerReference 1 (n + 1)
  let f : Fin (n + 1) → O := fun i => eval (s.take (i.val + 1))
  have hlen : s.length = n + 1 := muTowerReference_length 1 (n + 1)
  have hTS : IsLamTS 0 s := muTowerReference_isLamTS n
  refine ⟨hlen, ?_, eval_muTowerReference_take_one n, ?_⟩
  · intro i j hij
    have hlt : i.val + 1 < j.val + 1 := Nat.add_lt_add_right hij 1
    have hiTS : IsLamTS 0 (s.take (i.val + 1)) :=
      tracking_prefix_ts hTS (by omega) (by rw [hlen]; omega)
    have hjTS : IsLamTS 0 (s.take (j.val + 1)) :=
      tracking_prefix_ts hTS (by omega) (by rw [hlen]; omega)
    let xs := s.take (j.val + 1)
    let p := xs.take (i.val + 1)
    let d := xs.drop (i.val + 1)
    have hEd : p ++ d = xs := List.take_append_drop _ _
    have hEp : p = s.take (i.val + 1) := by simp [p, xs, List.take_take, Nat.min_eq_left hlt.le]
    have hdn : d ≠ [] := by
      apply List.ne_nil_of_length_pos
      simpa [d, xs, List.length_take, min_eq_left (by rw [hlen]; omega : j.val + 1 ≤ s.length)] using hlt
    have hlex : SeqLexLT (s.take (i.val + 1)) xs := by
      rw [← hEp, ← hEd]
      exact SeqLexLT.of_prefix p hdn
    exact ((Wilken2021W25Evaluator.repaired_thm336).2.2.2.1 _ _ ⟨0, hiTS⟩ ⟨0, hjTS⟩).1 hlex
  · intro i
    have hb := eval_muTowerReference_take_in_band n (k := i.val + 1) (by omega) (by omega)
    exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩

/-- `towerID` is monotone in `n : ℕ`. -/
theorem towerID_monotone : Monotone towerID := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [towerID_eq_thetaSup, towerID_eq_thetaSup]
    exact (thetaSup_lt_succ stdLadder (Nat.succ_pos m)).le

/-- Strict separation of tower bands: for `n < m`, every prefix evaluation of
`muTowerReference 1 (n + 1)` is strictly less than every prefix evaluation of
`muTowerReference 1 (m + 1)`. -/
theorem tower_band_disjoint {n m : ℕ} (hnm : n < m)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁' : k₁ ≤ n + 1) (hk₂ : 1 ≤ k₂) (hk₂' : k₂ ≤ m + 1) :
    eval ((muTowerReference 1 (n + 1)).take k₁) < eval ((muTowerReference 1 (m + 1)).take k₂) := by
  have h1 := (eval_muTowerReference_take_in_band n hk₁ hk₁').2.2.2.1
  have h2 := (eval_muTowerReference_take_in_band m hk₂ hk₂').2.1
  have hstep : towerID (n + 1) ≤ towerID m := towerID_monotone (Nat.succ_le_of_lt hnm)
  exact h1.trans_le (hstep.trans h2)

end TowerBandLocalization

/-! ### 3. Level-by-level `chainValue (d + 2)` upper-bound reduction for `HEIGHT (Rich)` -/

section LevelByLevelRichReduction

/-- For any `R` presenting `(· ≤ 2)`, `chainValue n` is at most the top of any `n`-point
strictly increasing `R 2`-chain (`n > 0`). -/
theorem chainValue_le_top_of_chain_any {R : Rows} (hR : presents (· ≤ 2) false R)
    {n : ℕ} (hn : 0 < n) (f : Fin n → O) (hmono : StrictMono f)
    (hrel : ∀ i j : Fin n, i ≤ j → R 2 (f i) (f j)) :
    chainValue n ≤ f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  have hp : pattern 2 (chainCode n) := chainCode_pattern hn
  have hsz : size (chainCode n) = n := chainCode_size n
  let g : Fin (size (chainCode n)) → O := fun i => f ⟨i.val, by omega⟩
  have hg_mono : StrictMono g := fun i j hij => hmono (Fin.mk_lt_mk.2 hij)
  have hcov : covers R 2 (chainCode n) g := by
    refine ⟨hg_mono, ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact (hR.1 _ _).mpr (hg_mono.monotone ((rel_zero_iff ..).mp hij))
    · have hle : (⟨i.val, by omega⟩ : Fin n) ≤ ⟨j.val, by omega⟩ :=
        rel_le hp (by decide) i.isLt j.isLt hpos hk hij
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact rows2_rows1 hR (hrel _ _ hle)
      · exact hrel _ _ hle
  let last : Fin (size (chainCode n)) := ⟨size (chainCode n) - 1, Nat.sub_lt hp.1 (by decide)⟩
  have hgr : IsGreatest (Set.range g) (g last) := by
    refine ⟨⟨last, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hg_mono.monotone (Nat.le_sub_one_of_lt i.isLt)
  have hbound := (codeValue_valueIs hR hp).2 ⟨g, hcov, hgr⟩
  rw [codeValue_eq_canonical hR hp] at hbound
  have hlast_eq : g last = f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
    dsimp [g, last]
    congr 1
    exact Fin.ext (by simp [hsz])
  rwa [hlast_eq] at hbound

/-- The `d + 1` adjacent native `R 2` steps along the `(d + 2)`-vertex Wilken tower band
`muTowerReference 1 (d + 2)` inside `[towerID (d + 1), alphaPlus stdΩ (towerID (d + 1)))`. -/
def TowerBandPrefixSteps (R : Rows) (d : ℕ) : Prop :=
  ∀ i : Fin (d + 1),
    let s := muTowerReference 1 (d + 2)
    R 2 (eval (s.take (i.val + 1))) (eval (s.take (i.val + 2)))

/-- Adjacent `R 2` steps along `muTowerReference 1 (d + 2)` extend by transitivity and
reflexivity to all pairs `i ≤ j` in `Fin (d + 2)`. -/
theorem towerBand_all_pairs {R : Rows} (hR : presents (· ≤ 2) false R) {d : ℕ}
    (hstep : TowerBandPrefixSteps R d) :
    ∀ i j : Fin (d + 2), i ≤ j →
      R 2 (eval ((muTowerReference 1 (d + 2)).take (i.val + 1)))
          (eval ((muTowerReference 1 (d + 2)).take (j.val + 1))) := by
  let s := muTowerReference 1 (d + 2)
  have H (i : Fin (d + 2)) : ∀ j : ℕ, ∀ hj : j < d + 2, i.val ≤ j →
      R 2 (eval (s.take (i.val + 1))) (eval (s.take (j + 1))) := by
    intro j
    induction j with
    | zero =>
      intro hj hle
      have hi0 : i.val = 0 := le_antisymm hle (Nat.zero_le _)
      rw [hi0]
      exact RnSerialCalibration.rows_refl hR (by decide) le_rfl _
    | succ j ih =>
      intro hj hle
      by_cases heq : i.val = j + 1
      · rw [heq]
        exact RnSerialCalibration.rows_refl hR (by decide) le_rfl _
      · have hij : i.val ≤ j := by omega
        have hj' : j < d + 2 := by omega
        exact presented_row_trans hR le_rfl (ih hj' hij) (hstep ⟨j, by omega⟩)
  intro i j hij
  exact H i j.val j.isLt hij

/-- **Level-by-level `chainValue` upper bound**: if the `d + 1` adjacent `R 2` steps hold on
`muTowerReference 1 (d + 2)`, then `chainValue (d + 2) ≤ eval (muTowerReference 1 (d + 2))`. -/
theorem chainValue_le_eval_muTowerReference_of_band_steps {R : Rows}
    (hR : presents (· ≤ 2) false R) {d : ℕ} (hstep : TowerBandPrefixSteps R d) :
    chainValue (d + 2) ≤ eval (muTowerReference 1 (d + 2)) := by
  let s := muTowerReference 1 (d + 2)
  let f : Fin (d + 2) → O := fun i => eval (s.take (i.val + 1))
  have hband := wilken_tower_band_vertices (d + 1)
  have hle := chainValue_le_top_of_chain_any hR (Nat.zero_lt_succ (d + 1)) f hband.2.1
    (towerBand_all_pairs hR hstep)
  have htop : f ⟨(d + 2) - 1, Nat.sub_lt (Nat.zero_lt_succ (d + 1)) Nat.zero_lt_one⟩ = eval s := by
    change eval (s.take (d + 2)) = eval s
    have htake : s.take (d + 2) = s := by
      have hlen : s.length = d + 2 := muTowerReference_length 1 (d + 2)
      rw [← hlen]; exact List.take_length
    rw [htake]
  rwa [htop] at hle

/-- **Sharp band upper bound**: `TowerBandPrefixSteps R d` implies
`chainValue (d + 2) < alphaPlus stdΩ (towerID (d + 1)) < towerID (d + 2)`. -/
theorem chainValue_lt_alphaPlus_of_band_steps {R : Rows}
    (hR : presents (· ≤ 2) false R) {d : ℕ} (hstep : TowerBandPrefixSteps R d) :
    chainValue (d + 2) < alphaPlus stdΩ (towerID (d + 1)) ∧
    chainValue (d + 2) < towerID (d + 2) := by
  have h1 := chainValue_le_eval_muTowerReference_of_band_steps hR hstep
  have htake : (muTowerReference 1 (d + 2)).take (d + 2) = muTowerReference 1 (d + 2) :=
    List.take_of_length_le (muTowerReference_length 1 (d + 2)).le
  have hb := eval_muTowerReference_take_in_band (d + 1) (k := d + 2) (by omega) le_rfl
  dsimp only at hb
  rw [htake] at hb
  exact ⟨h1.trans_lt hb.2.2.1, h1.trans_lt hb.2.2.2.1⟩

/-- **First open level (`d = 1`, `chainValue 3`)**: two explicit `R 2` edges on
`s := muTowerReference 1 3` suffice for `chainValue 3 < alphaPlus stdΩ (towerID 2) < towerID 3`. -/
theorem chainValue_three_lt_alphaPlus_towerID_two_of_two_steps {R : Rows}
    (hR : presents (· ≤ 2) false R)
    (h01 : R 2 (towerID 2) (eval ((muTowerReference 1 3).take 2)))
    (h12 : R 2 (eval ((muTowerReference 1 3).take 2)) (eval (muTowerReference 1 3))) :
    chainValue 3 ≤ eval (muTowerReference 1 3) ∧
    chainValue 3 < alphaPlus stdΩ (towerID 2) ∧
    chainValue 3 < towerID 3 := by
  have hstep : TowerBandPrefixSteps R 1 := by
    intro i
    fin_cases i
    · simpa [eval_muTowerReference_take_one 2] using h01
    · have htake : (muTowerReference 1 3).take 3 = muTowerReference 1 3 := by
        have hlen : (muTowerReference 1 3).length = 3 := muTowerReference_length 1 3
        rw [← hlen]; exact List.take_length
      simpa [htake] using h12
  exact ⟨chainValue_le_eval_muTowerReference_of_band_steps hR hstep,
    (chainValue_lt_alphaPlus_of_band_steps hR hstep).1,
    (chainValue_lt_alphaPlus_of_band_steps hR hstep).2⟩

/-- **Cofinal band-step criterion for `Rich R (oneInf stdΩ)` and `coreBound ≤ oneInf stdΩ`**:
cofinal `TowerBandPrefixSteps R N` implies `Rich R (oneInf stdΩ)` and `coreBound ≤ oneInf stdΩ`. -/
theorem rich_oneInf_of_cofinal_band_steps {R : Rows} (hR : presents (· ≤ 2) false R)
    (hcof : ∀ d : ℕ, ∃ N : ℕ, d ≤ N ∧ TowerBandPrefixSteps R N) :
    Rich R (oneInf stdΩ) ∧ coreBound ≤ oneInf stdΩ := by
  have hle : coreBound ≤ oneInf stdΩ := by
    rw [HeightChainReachUpsilon.coreBound_eq_iSup_chainValue]
    refine Ordinal.iSup_le fun d => ?_
    obtain ⟨N, hdN, hstep⟩ := hcof d
    have hmono : chainValue (d + 2) ≤ chainValue (N + 2) :=
      HeightChainReachUpsilon.chainValue_strictMono.monotone hdN
    have hlt := (chainValue_lt_alphaPlus_of_band_steps hR hstep).2
    exact (hmono.trans_lt (hlt.trans (towerID_lt_W (N + 2)))).le
  exact ⟨(rich_iff hR (oneInf stdΩ)).2 hle, hle⟩

end LevelByLevelRichReduction

/-! ### 4. Uniform `ϑ²₀(Ω₁^(d+1))` lower-bound alignment on `nativeChainIndex d` and `chainValue (d + 2)` -/

section UniformThetaLowerAlignment

/-- Unconditional uniform `ϑ²₀` lower bound on `nativeChainIndex d`:
`theta stdΩ 2 0 (Ω₁ ^ (d + 1)) ≤ nativeChainIndex d` for every `d : ℕ`. -/
theorem theta_opow_nat_le_nativeChainIndex (d : ℕ) :
    theta stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) ≤ nativeChainIndex d := by
  rw [theta_std_two_zero_opow_nat d]
  exact svoStep_le_valueIndex_chain d

/-- Unconditional uniform `ϑ²₀` strict lower bound on `chainValue (d + 2)`:
`theta stdΩ 2 0 (Ω₁ ^ (d + 1)) < chainValue (d + 2)` for every `d : ℕ`. -/
theorem theta_opow_nat_lt_chainValue (d : ℕ) :
    theta stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) < chainValue (d + 2) := by
  rw [theta_std_two_zero_opow_nat d]
  exact svoStep_lt_chainValue d

/-- Every finite-power `ϑ²₀(Ω₁^(d+1))` lower bound lies strictly below `smallVeblenOrdinal`
and hence strictly below `towerID 1 = thetaSup stdΩ 2 0`. -/
theorem theta_opow_nat_lt_towerID_one (d : ℕ) :
    theta stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) < smallVeblenOrdinal ∧
    smallVeblenOrdinal < towerID 1 := by
  rw [theta_std_two_zero_opow_nat d, towerID_eq_thetaSup]
  have h1_lt : (1 : O) < smallVeblenOrdinal :=
    (FiniteArityVeblen.one_lt_svoStep 0).trans_le (svo_eq_iSup ▸ Ordinal.le_iSup svoStep 0)
  have h0_lt : (0 : O) < smallVeblenOrdinal := zero_lt_one.trans h1_lt
  have h1 : svoStep d < smallVeblenOrdinal := by
    refine V_lt_svo (1 :: List.replicate d 0) 0 ?_ h0_lt
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hrep
    · exact h1_lt
    · rw [List.mem_replicate.1 hrep |>.2]
      exact h0_lt
  have h2 : smallVeblenOrdinal < thetaSup stdΩ 2 0 :=
    svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup
  exact ⟨h1, h2⟩

/-- Combined unconditional lower-bound chain at the Small Veblen Ordinal:
`theta stdΩ 2 0 (Ω₁ ^ ω) = smallVeblenOrdinal ≤ A ≤ coreBound` and
`smallVeblenOrdinal < towerID 1 < oneInf stdΩ`. -/
theorem theta_opow_omega_le_answer_le_coreBound :
    theta stdΩ 2 0 (Ω₁ ^ (ω : O)) = smallVeblenOrdinal ∧
    smallVeblenOrdinal ≤ A ∧
    A ≤ coreBound ∧
    smallVeblenOrdinal < towerID 1 ∧
    towerID 1 < oneInf stdΩ := by
  refine ⟨theta_std_two_zero_opow_omega, smallVeblenOrdinal_le_canonicalAnswer,
    RnAnswerCoreReduction.answer_le_coreBound, ?_, towerID_lt_W 1⟩
  rw [towerID_eq_thetaSup]
  exact svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup

end UniformThetaLowerAlignment

/-! ### 5. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.1 1 .zero, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.1 1 .zero, by decide⟩
private def nOmegaPow3 : NONote := ⟨.oadd nOmegaPowOmega.1 1 .zero, by decide⟩
private def nOmegaPow3Plus : NONote :=
  ⟨.oadd nOmegaPowOmega.1 1 (.oadd nOmega.1 1 (.oadd nOne.1 1 .zero)), by decide⟩
private def nOmegaPow3End : NONote :=
  ⟨.oadd nOmegaPowOmega.1 1 (.oadd nOmega.1 1 (.oadd nOne.1 1 (.oadd .zero 1 .zero))), by decide⟩

/-- Base `ω`-tower check below `ε₀`: `endpoint (ω ^ ω ^ ω) = ω ^ ω ^ ω + ω ^ ω + ω + 1`. -/
theorem r1_check_omega_opow_omega_opow_omega :
    endpoint nOmegaPow3.val = nOmegaPow3End.val := by
  decide

/-- Interval check for `ω ^ ω ^ ω ≤₁ ω ^ ω ^ ω + ω ^ ω + ω`. -/
theorem r1_interval_omega_opow_omega_opow_omega :
    intervalCheck nOmegaPow3 nOmegaPow3Plus = true := by
  decide

/-- Interval check at the exact endpoint: `ω ^ ω ^ ω ≤₁ ω ^ ω ^ ω + ω ^ ω + ω + 1`. -/
theorem r1_interval_omega_opow_omega_opow_omega_past :
    intervalCheck nOmegaPow3 nOmegaPow3End = true := by
  decide

end R1CalculatorChecks

#print axioms nest_one_add_one_lt_succ
#print axioms alphaPlus_towerID_lt_succ
#print axioms isEps_alphaPlus_towerID
#print axioms locLen_alphaPlus_towerID_eq_one
#print axioms eval_singleton_towerID
#print axioms eval_singleton_alphaPlus_towerID
#print axioms wilken_kappa_fixed_alphaPlus_towerID
#print axioms eval_muTowerReference_take_in_band
#print axioms wilken_tower_band_vertices
#print axioms tower_band_disjoint
#print axioms chainValue_le_eval_muTowerReference_of_band_steps
#print axioms chainValue_lt_alphaPlus_of_band_steps
#print axioms chainValue_three_lt_alphaPlus_towerID_two_of_two_steps
#print axioms rich_oneInf_of_cofinal_band_steps
#print axioms theta_opow_nat_le_nativeChainIndex
#print axioms theta_opow_nat_lt_chainValue
#print axioms theta_opow_nat_lt_towerID_one
#print axioms theta_opow_omega_le_answer_le_coreBound
#print axioms r1_check_omega_opow_omega_opow_omega
#print axioms r1_interval_omega_opow_omega_opow_omega
#print axioms r1_interval_omega_opow_omega_opow_omega_past

end LogicUnity.CrossRepo.HeightRichTowerBands
