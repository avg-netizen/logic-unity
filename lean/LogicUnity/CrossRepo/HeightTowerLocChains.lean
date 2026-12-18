import LogicUnity.CrossRepo.Wilken2021Iota
import LogicUnity.CrossRepo.Wilken2021R2Bridge
import LogicUnity.CrossRepo.HeightThetaTwoLevel
import LogicUnity.CrossRepo.RnFirstPairWitness
import LogicUnity.CrossRepo.RnChainVeblenCube
import LogicUnity.CrossRepo.RoadmapHeight
import R1Calculator

/-!
# HEIGHT: Uniform-in-Level Wilken Tower Epsilon/Localization Structure,
Arbitrary-Length Localization Chains, and Pure-`R₂` `chainValue 2` Calibration

Advances active `ROADMAP.md` target **HEIGHT** (`coreBound = Wilken2021.oneInf stdΩ`),
complementary to `HeightWitnessSplit`, `HeightThetaTwoLevel`, `HeightThetaGammaZero`,
`HeightThetaSvo`, `HeightUniformLevels`, `HeightCoreThetaDichotomy`, and
`HeightChainReachUpsilon`:

1. **Uniform-in-`n` Wilken tower epsilon closure and trivial localization (Carlson–Wilken 2012 Cor. 7.11 side):**
   - `nest_ge_Omega`: `stdΩ m ≤ nest stdΩ n m` for `m ≤ n`.
   - `thetaSup_eq_thetaLim_nest`: `thetaSup stdΩ (n + 1) 0 = thetaLim stdΩ 0 (nest stdΩ (n + 1) 1)`.
   - `thetaSup_isTheta0`: `IsTheta0 stdΩ (thetaSup stdΩ (n + 1) 0)` for all `n : ℕ`.
   - `arg0_thetaSup`, `argD_thetaSup`, `argE_thetaSup`:
     `arg0 stdΩ (thetaSup stdΩ (n + 1) 0) = nest stdΩ (n + 1) 1`, `argD ≠ 0`, `argE = 0`.
   - `isEps_thetaSup`: `ω ^ thetaSup stdΩ (n + 1) 0 = thetaSup stdΩ (n + 1) 0` for all `n : ℕ`.
   - `isEps_oneInf`: `ω ^ oneInf stdΩ = oneInf stdΩ` unconditionally.
   - `PSet_thetaSup_eq_singleton`, `loc_thetaSup_one`, `locLen_thetaSup_eq_one`:
     for every `n : ℕ`, `PSet stdΩ 0 0 (thetaSup stdΩ (n + 1) 0) = {thetaSup stdΩ (n + 1) 0}`
     and `locLen stdΩ (thetaSup stdΩ (n + 1) 0) = 1`.

2. **Uniform-in-`d` descending-level localization chains of arbitrary finite length (Carlson–Wilken 2012 Cor. 7.14 side):**
   - `locChain d k` (`0 ≤ k ≤ d`): explicit nested `thetaLim stdΩ 0` chain below `thetaSup stdΩ 2 0`.
   - `locChain_strictMono`, `locChain_lt_thetaSup_two`, `locChain_lt_oneInf`.
   - `lvl_locChain_strictAnti`: fixed-point levels `lvl stdΩ 0 (arg0 stdΩ (locChain d k)) = stdΩ 1 * (d + 1 - k)`
     strictly decrease along the chain.
   - `PSet_locChain_eq`: `PSet stdΩ 0 0 (locChain d k) = {locChain d j | j ≤ k}`.
   - `loc_locChainTop`, `locLen_locChainTop`:
     `loc stdΩ (locChain d d) (i + 1) = locChain d i` for `i ≤ d` and `locLen stdΩ (locChain d d) = d + 1`.

3. **Exact pure-`R₂` calibration of the base `<₂`-chain `chainValue 2`:**
   - `chainValue_two_eq`: `chainValue 2 = ε_ 0 * (ω + 1)`.
   - `chainValue_two_lt_eps_one`: `chainValue 2 < ε_ 1`.
   - `chainValue_two_lt_thetaSup_two`: `chainValue 2 < thetaSup stdΩ 2 0`.
   - `chainValue_two_lt_oneInf`: `chainValue 2 < oneInf stdΩ`.

4. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightTowerLocChains

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 Set
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.RnChainVeblenCube (chainCode chainValue chainValue_spec
  chainCode_size chainCode_first chainCode_second chainCode_pattern)
open LogicUnity.CrossRepo.RnFirstPairWitness (firstPair_witness_of_presents
  firstTarget_eq_epsilon_mul_omega_succ)
open LogicUnity.CrossRepo.RnFirstPairMinima (firstTarget firstTarget_le)
open LogicUnity.CrossRepo.HeightThetaTwoLevel (theta_std_two_zero_Omega1_add_eq_eps)
open scoped Ordinal

abbrev O := Ordinal.{0}
local notation "Ω₁" => stdΩ 1
local notation "Ω₂" => stdΩ 2

/-! ### 1. Uniform-in-`n` Wilken tower epsilon closure and trivial localization -/

theorem nest_lt_Omega_succ {n m : ℕ} (hmn : m ≤ n) : nest stdΩ n m < stdΩ (m + 1) := by
  rw [nest_eq stdLadder hmn]
  exact (bigTheta_collapse stdLadder (Nat.lt_succ_of_le hmn) 1).1

theorem Omega_le_nest {n m : ℕ} : stdΩ m ≤ nest stdΩ n m := by
  rw [nest]
  split_ifs with h
  · exact Omega_le_thetaLim stdLadder m _
  · exact Omega_le_thetaLim stdLadder m 0

theorem nest_isPrincipal {n m : ℕ} : IsPrincipal (· + ·) (nest stdΩ n m) := by
  rw [nest]
  split_ifs with h
  · exact thetaLim_principal stdLadder m _
  · exact thetaLim_principal stdLadder m 0

theorem nest_lt_thetaLimSup {n m : ℕ} (hmn : m ≤ n) : nest stdΩ n m < thetaLimSup stdΩ m := by
  have h1 : nest stdΩ n m = bigTheta stdΩ (n + 1) 1 m := nest_eq stdLadder hmn
  have h2 : bigTheta stdΩ (n + 1) 1 m < thetaSup stdΩ (n + 1) m :=
    lt_thetaSup stdLadder (Nat.lt_succ_of_le hmn) 1
  have h3 : thetaSup stdΩ (n + 1) m ≤ thetaLimSup stdΩ m := by
    unfold thetaLimSup
    have hidx : (n - m) + m + 1 = n + 1 := by omega
    have := Ordinal.le_iSup (fun d : ℕ => thetaSup stdΩ (d + m + 1) m) (n - m)
    simpa only [hidx] using this
  exact (h1 ▸ h2).trans_le h3

theorem thetaSup_eq_thetaLim_nest (n : ℕ) :
    thetaSup stdΩ (n + 1) 0 = thetaLim stdΩ 0 (nest stdΩ (n + 1) 1) := by
  rw [thetaSup_eq_nest stdLadder (Nat.succ_pos n)]
  rw [nest, if_pos (Nat.succ_pos n)]

theorem thetaSup_lt_oneInf (n : ℕ) : thetaSup stdΩ (n + 1) 0 < oneInf stdΩ :=
  (thetaSup_lt_succ stdLadder (Nat.succ_pos n)).trans_le
    (Ordinal.le_iSup (fun k => thetaSup stdΩ (k + 1) 0) (n + 1))

theorem thetaSup_isTheta0 (n : ℕ) : IsTheta0 stdΩ (thetaSup stdΩ (n + 1) 0) := by
  have hlt1 : thetaSup stdΩ (n + 1) 0 < Ω₁ := thetaSup_lt stdLadder (Nat.succ_pos n)
  have hT : TLim stdΩ 0 (thetaSup stdΩ (n + 1) 0) :=
    (TLim_zero_iff_lt_oneInf stdLadder hlt1).2 (thetaSup_lt_oneInf n)
  have hP : IsPrincipal (· + ·) (thetaSup stdΩ (n + 1) 0) := by
    rw [thetaSup_eq_thetaLim_nest]
    exact thetaLim_principal stdLadder 0 _
  have hge : stdΩ 0 ≤ thetaSup stdΩ (n + 1) 0 := by
    rw [thetaSup_eq_thetaLim_nest]
    exact Omega_le_thetaLim stdLadder 0 _
  exact ⟨hT, hP, hge, hlt1⟩

theorem arg0_thetaSup (n : ℕ) :
    arg0 stdΩ (thetaSup stdΩ (n + 1) 0) = nest stdΩ (n + 1) 1 := by
  rw [thetaSup_eq_thetaLim_nest]
  exact arg0_thetaLim stdLadder (nest_lt_thetaLimSup (by omega))

theorem Omega_one_dvd_nest_one (n : ℕ) : Ω₁ ∣ nest stdΩ (n + 1) 1 := by
  have hle : Ω₁ ≤ nest stdΩ (n + 1) 1 := Omega_le_nest
  have hP1 : IsPrincipal (· + ·) Ω₁ := stdLadder.principal 1
  have hPn : IsPrincipal (· + ·) (nest stdΩ (n + 1) 1) := nest_isPrincipal
  have hne1 : Ω₁ ≠ 0 := (stdLadder.pos 1).ne'
  have hnen : nest stdΩ (n + 1) 1 ≠ 0 := (stdLadder.pos 1 |>.trans_le hle).ne'
  exact principal_dvd_of_le hP1 hne1 hPn hnen hle

theorem argD_thetaSup (n : ℕ) :
    argD stdΩ (thetaSup stdΩ (n + 1) 0) = nest stdΩ (n + 1) 1 := by
  unfold argD
  rw [arg0_thetaSup]
  have h := (lvl_split stdLadder (m := 0) (Δ := nest stdΩ (n + 1) 1) (η := 0)
    (Omega_one_dvd_nest_one n) (stdLadder.pos 1)).1
  simpa using h

theorem argE_thetaSup (n : ℕ) :
    argE stdΩ (thetaSup stdΩ (n + 1) 0) = 0 := by
  unfold argE
  rw [arg0_thetaSup]
  exact Ordinal.mod_eq_zero_of_dvd (Omega_one_dvd_nest_one n)

theorem argD_thetaSup_ne_zero (n : ℕ) :
    argD stdΩ (thetaSup stdΩ (n + 1) 0) ≠ 0 := by
  rw [argD_thetaSup]
  exact ((stdLadder.pos 1).trans_le Omega_le_nest).ne'

/-- **Uniform-in-`n` epsilon closure**: every Wilken tower level `thetaSup stdΩ (n + 1) 0`
is an epsilon number (`ω ^ x = x`). -/
theorem isEps_thetaSup (n : ℕ) :
    (ω : O) ^ thetaSup stdΩ (n + 1) 0 = thetaSup stdΩ (n + 1) 0 :=
  (eps_of_argD_ne_zero stdLadder (thetaSup_isTheta0 n) (argD_thetaSup_ne_zero n)).1

/-- **Unconditional epsilon closure of `oneInf stdΩ`**: `ω ^ oneInf stdΩ = oneInf stdΩ`. -/
theorem isEps_oneInf : (ω : O) ^ oneInf stdΩ = oneInf stdΩ := by
  have hlim : Order.IsSuccLimit (oneInf stdΩ) := by
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨(zero_lt_one.trans one_lt_std_oneInf).ne', fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx.lt
    have hlim_n : Order.IsSuccLimit (thetaSup stdΩ (n + 1) 0) := by
      rw [← isEps_thetaSup n]
      exact isSuccLimit_opow_left isSuccLimit_omega0
        ((zero_lt_one.trans_le (stdΩ_zero ▸ (thetaSup_isTheta0 n).2.2.1)).ne')
    exact hx.2 (lt_add_one x) ((hlim_n.add_one_lt hn).trans (thetaSup_lt_oneInf n))
  apply le_antisymm
  · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
    refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
    calc (ω : O) ^ x ≤ (ω : O) ^ thetaSup stdΩ (n + 1) 0 :=
          Ordinal.opow_le_opow_right omega0_pos hn.le
      _ = thetaSup stdΩ (n + 1) 0 := isEps_thetaSup n
      _ ≤ oneInf stdΩ := Ordinal.le_iSup (fun k => thetaSup stdΩ (k + 1) 0) n
  · exact (isNormal_opow one_lt_omega0).strictMono.le_apply

/-- Helper: no ordinal in `[1, Ω₁)` is a `Sub stdΩ 0`-subterm of `0`. -/
private theorem not_sub_zero_of_pos {γ : O} (hγ : 0 < γ) : ¬ Sub stdΩ 0 γ 0 := by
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

/-- Helper: no ordinal in `[1, Ω₁)` is a `Sub stdΩ 0`-subterm of `nest stdΩ n m` for `1 ≤ m ≤ n`. -/
theorem not_sub_nest_of_lt_Omega_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {γ : O} (hpos : 0 < γ) (hlt : γ < Ω₁) : ¬ Sub stdΩ 0 γ (nest stdΩ n m) := by
  suffices H : ∀ d m, 1 ≤ m → m + d = n → ¬ Sub stdΩ 0 γ (nest stdΩ n m) from
    H (n - m) m hm (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm' hmd hsub
    have heq : nest stdΩ n m = thetaLim stdΩ m 0 := by
      rw [nest, if_neg (by omega)]
    rw [heq] at hsub
    have h0dom : (0 : O) < thetaLimSup stdΩ (m + 1) :=
      (stdLadder.pos (m + 1)).trans (Omega_lt_thetaLimSup stdLadder m)
    rcases Sub.app_cases stdLadder hsub h0dom with rfl | ⟨_, hs0⟩
    · have hge : Ω₁ ≤ thetaLim stdΩ m 0 :=
        (stdLadder.strictMono.monotone hm').trans (Omega_le_thetaLim stdLadder m 0)
      exact hlt.not_ge hge
    · exact not_sub_zero_of_pos hpos hs0
  | succ d ih =>
    intro m hm' hmd hsub
    have heq : nest stdΩ n m = thetaLim stdΩ m (nest stdΩ n (m + 1)) := by
      rw [nest, if_pos (by omega)]
    rw [heq] at hsub
    have hdom : nest stdΩ n (m + 1) < thetaLimSup stdΩ (m + 1) :=
      nest_lt_thetaLimSup (by omega)
    rcases Sub.app_cases stdLadder hsub hdom with rfl | ⟨_, hs'⟩
    · have hge : Ω₁ ≤ thetaLim stdΩ m (nest stdΩ n (m + 1)) :=
        (stdLadder.strictMono.monotone hm').trans (Omega_le_thetaLim stdLadder m _)
      exact hlt.not_ge hge
    · exact ih (m + 1) (by omega) (by omega) hs'

/-- Uniformly for all `n : ℕ`, `PSet stdΩ 0 0 (thetaSup stdΩ (n + 1) 0)` is the singleton
`{thetaSup stdΩ (n + 1) 0}`. -/
theorem PSet_thetaSup_eq_singleton (n : ℕ) :
    PSet stdΩ 0 0 (thetaSup stdΩ (n + 1) 0) = {thetaSup stdΩ (n + 1) 0} := by
  ext γ
  constructor
  · rintro ⟨hsub, _, h1, hlt1⟩
    rw [thetaSup_eq_thetaLim_nest] at hsub ⊢
    rcases Sub.app_cases stdLadder hsub (nest_lt_thetaLimSup (by omega)) with rfl | ⟨_, hs'⟩
    · rfl
    · exfalso
      have hpos : 0 < γ := zero_lt_one.trans_le (stdΩ_zero ▸ h1)
      exact not_sub_nest_of_lt_Omega_one (by omega) (by omega) hpos hlt1 hs'
  · rintro rfl
    exact (thetaSup_isTheta0 n).self_mem

theorem one_lt_thetaSup (n : ℕ) : (1 : O) < thetaSup stdΩ (n + 1) 0 := by
  have h := (eps_of_argD_ne_zero stdLadder (thetaSup_isTheta0 n) (argD_thetaSup_ne_zero n)).2
  simpa [stdΩ_zero] using h

theorem loc_thetaSup_one (n : ℕ) :
    loc stdΩ (thetaSup stdΩ (n + 1) 0) 1 = thetaSup stdΩ (n + 1) 0 := by
  have h0lt : loc stdΩ (thetaSup stdΩ (n + 1) 0) 0 < thetaSup stdΩ (n + 1) 0 := by
    rw [loc_zero, stdΩ_zero]
    exact one_lt_thetaSup n
  rw [loc_succ_of_lt h0lt]
  have hmem := (locNext_spec stdLadder (thetaSup_isTheta0 n) h0lt).1
  rw [PSet_thetaSup_eq_singleton] at hmem
  exact mem_singleton_iff.1 hmem

/-- **Uniform-in-`n` trivial localization (Carlson–Wilken 2012 Cor. 7.11 side)**:
every Wilken tower level `thetaSup stdΩ (n + 1) 0` has localization length `1`. -/
theorem locLen_thetaSup_eq_one (n : ℕ) :
    locLen stdΩ (thetaSup stdΩ (n + 1) 0) = 1 := by
  unfold locLen
  have h1 : 1 ∈ {i | loc stdΩ (thetaSup stdΩ (n + 1) 0) i = thetaSup stdΩ (n + 1) 0} :=
    loc_thetaSup_one n
  have h0 : 0 ∉ {i | loc stdΩ (thetaSup stdΩ (n + 1) 0) i = thetaSup stdΩ (n + 1) 0} := by
    change loc stdΩ (thetaSup stdΩ (n + 1) 0) 0 ≠ thetaSup stdΩ (n + 1) 0
    rw [loc_zero, stdΩ_zero]
    exact (one_lt_thetaSup n).ne
  have hle : sInf {i | loc stdΩ (thetaSup stdΩ (n + 1) 0) i = thetaSup stdΩ (n + 1) 0} ≤ 1 :=
    Nat.sInf_le h1
  have hne0 : sInf {i | loc stdΩ (thetaSup stdΩ (n + 1) 0) i = thetaSup stdΩ (n + 1) 0} ≠ 0 := by
    intro hz
    have hmem := Nat.sInf_mem ⟨1, h1⟩
    rw [hz] at hmem
    exact h0 hmem
  omega

/-! ### 2. Uniform-in-`d` descending-level localization chains of arbitrary finite length -/

/-- Auxiliary: `Ω₁ * (m : O)` lies in `TLim stdΩ 1` for every `m : ℕ`. -/
theorem TLim_Omega_one_mul_nat (m : ℕ) : TLim stdΩ 1 (Ω₁ * (m : O)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact TLim.lowΩ (stdLadder.pos 1)
  | succ m ih =>
    rw [Nat.cast_succ, mul_add_one]
    have hΩ1 : TLim stdΩ 1 Ω₁ := by
      have h0 : TLim stdΩ 1 (0 : O) := TLim.lowΩ (stdLadder.pos 1)
      have h := TLim.high (Ω := stdΩ) (m := 1) (k := 1) le_rfl (stdLadder.pos 3) h0
      rwa [thetaLim_zero stdLadder 1] at h
    exact TLim.add ih hΩ1

/-- Auxiliary: `Ω₁ * (m : O)` lies in `T stdΩ 2 0` and `< thetaSup stdΩ 2 1` for every `m : ℕ`. -/
theorem T_two_zero_Omega_one_mul_nat (m : ℕ) : T stdΩ 2 0 (Ω₁ * (m : O)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact Hull.zero_mem stdLadder
  | succ m ih =>
    rw [Nat.cast_succ, mul_add_one]
    have hΩ1 : T stdΩ 2 0 Ω₁ := by
      have h : C stdΩ 2 0 Ω₂ 0 (theta stdΩ 2 1 0) :=
        Hull.high (by omega) (by omega) (stdLadder.pos 3) (Hull.zero_mem stdLadder)
      rwa [theta_zero (by omega) stdLadder] at h
    exact Hull.add ih hΩ1

/-- Auxiliary: `Ω₁ * (m : O) < thetaSup stdΩ 2 1` for every `m : ℕ`. -/
theorem Omega_one_mul_nat_lt_thetaSup_two_one (m : ℕ) :
    Ω₁ * (m : O) < thetaSup stdΩ 2 1 := by
  have hT2 : T stdΩ 2 1 (Ω₁ * (m : O)) := by
    induction m with
    | zero =>
      rw [Nat.cast_zero, mul_zero]
      exact Hull.zero_mem stdLadder
    | succ m ih =>
      rw [Nat.cast_succ, mul_add_one]
      have hΩ1 : T stdΩ 2 1 Ω₁ := by
        have h : C stdΩ 2 1 (stdΩ 3) 0 (theta stdΩ 2 1 0) :=
          Hull.self (stdLadder.pos 3) (Hull.zero_mem stdLadder)
        rwa [theta_zero (by omega) stdLadder] at h
      exact Hull.add ih hΩ1
  have hlt2 : Ω₁ * (m : O) < Ω₂ := by
    clear hT2
    induction m with
    | zero => simpa using stdLadder.pos 2
    | succ m ih =>
      rw [Nat.cast_succ, mul_add_one]
      exact stdLadder.principal 2 ih (stdLadder.lt_succ 1)
  exact (T_iff_lt_thetaSup stdLadder (by omega) hlt2).1 hT2

/-- Auxiliary: no ordinal in `[1, Ω₁)` is a `Sub stdΩ 0`-subterm of `Ω₁ * (m : O)`. -/
theorem not_sub_Omega_one_mul_nat {m : ℕ} {γ : O} (hpos : 0 < γ) (hlt : γ < Ω₁) :
    ¬ Sub stdΩ 0 γ (Ω₁ * (m : O)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact not_sub_zero_of_pos hpos
  | succ m ih =>
    rw [Nat.cast_succ, mul_add_one]
    intro hsub
    rcases Sub.add_cases stdLadder hsub with rfl | h1 | h2
    · exact hlt.not_ge le_add_self
    · exact ih h1
    · have hΩ1 : Ω₁ = nest stdΩ 1 1 := by
        rw [nest, if_neg (lt_irrefl 1), thetaLim_zero stdLadder 1]
      rw [hΩ1] at h2
      exact not_sub_nest_of_lt_Omega_one le_rfl le_rfl hpos hlt h2

/-- Explicit descending-level localization chain of length `d + 1` below `thetaSup stdΩ 2 0`:
`locChain d 0 = ϑ₀(Ω₁ · (d + 1))`,
`locChain d (k + 1) = ϑ₀(Ω₁ · (d - k) + locChain d k)`. -/
noncomputable def locChain (d : ℕ) : ℕ → O
  | 0 => thetaLim stdΩ 0 (Ω₁ * ((d + 1 : ℕ) : O))
  | k + 1 => thetaLim stdΩ 0 (Ω₁ * ((d - k : ℕ) : O) + locChain d k)

/-- The argument of `locChain d k`. -/
noncomputable def locChainArg (d : ℕ) : ℕ → O
  | 0 => Ω₁ * ((d + 1 : ℕ) : O)
  | k + 1 => Ω₁ * ((d - k : ℕ) : O) + locChain d k

theorem locChain_eq (d k : ℕ) : locChain d k = thetaLim stdΩ 0 (locChainArg d k) := by
  cases k <;> rfl

theorem locChainArg_lt_thetaSup_two_one (d k : ℕ) :
    locChainArg d k < thetaSup stdΩ 2 1 ∧ locChain d k < thetaSup stdΩ 2 0 := by
  induction k with
  | zero =>
    have harg : locChainArg d 0 < thetaSup stdΩ 2 1 :=
      Omega_one_mul_nat_lt_thetaSup_two_one (d + 1)
    have hlt1 : thetaLim stdΩ 0 (locChainArg d 0) < Ω₁ :=
      thetaLim_lt stdLadder (harg.trans_le (Ordinal.le_iSup (fun i => thetaSup stdΩ (i + 2) 1) 0))
    have h2 : thetaLim stdΩ 0 (locChainArg d 0) = theta stdΩ 2 0 (locChainArg d 0) :=
      thetaLim_eq stdLadder (by omega) harg
    have hT : T stdΩ 2 0 (theta stdΩ 2 0 (locChainArg d 0)) :=
      Hull.self (harg.trans (thetaSup_lt stdLadder (by omega)))
        (T_two_zero_Omega_one_mul_nat (d + 1))
    refine ⟨harg, ?_⟩
    rw [locChain_eq, h2]
    exact (T_iff_lt_thetaSup stdLadder (by omega) (h2 ▸ hlt1)).1 hT
  | succ k ih =>
    have hmul : Ω₁ * ((d - k : ℕ) : O) < thetaSup stdΩ 2 1 :=
      Omega_one_mul_nat_lt_thetaSup_two_one (d - k)
    have hprev : locChain d k < Ω₁ :=
      ih.2.trans (thetaSup_lt stdLadder (by omega))
    have hprev1 : locChain d k < thetaSup stdΩ 2 1 :=
      hprev.trans (Omega_lt_thetaSup_top stdLadder 1)
    have hP21 : IsPrincipal (· + ·) (thetaSup stdΩ 2 1) := by
      rw [thetaSup_eq_nest stdLadder (by omega)]
      exact nest_isPrincipal
    have harg : locChainArg d (k + 1) < thetaSup stdΩ 2 1 := hP21 hmul hprev1
    have hlt1 : thetaLim stdΩ 0 (locChainArg d (k + 1)) < Ω₁ :=
      thetaLim_lt stdLadder (harg.trans_le (Ordinal.le_iSup (fun i => thetaSup stdΩ (i + 2) 1) 0))
    have h2 : thetaLim stdΩ 0 (locChainArg d (k + 1)) = theta stdΩ 2 0 (locChainArg d (k + 1)) :=
      thetaLim_eq stdLadder (by omega) harg
    have hprevT : T stdΩ 2 0 (locChain d k) :=
      (T_iff_lt_thetaSup stdLadder (by omega) hprev).2 ih.2
    have hT : T stdΩ 2 0 (theta stdΩ 2 0 (locChainArg d (k + 1))) :=
      Hull.self (harg.trans (thetaSup_lt stdLadder (by omega)))
        (Hull.add (T_two_zero_Omega_one_mul_nat (d - k)) hprevT)
    refine ⟨harg, ?_⟩
    rw [locChain_eq, h2]
    exact (T_iff_lt_thetaSup stdLadder (by omega) (h2 ▸ hlt1)).1 hT

theorem locChainArg_lt_thetaLimSup (d k : ℕ) :
    locChainArg d k < thetaLimSup stdΩ 1 :=
  (locChainArg_lt_thetaSup_two_one d k).1.trans_le
    (Ordinal.le_iSup (fun i => thetaSup stdΩ (i + 2) 1) 0)

theorem locChain_lt_thetaSup_two (d k : ℕ) : locChain d k < thetaSup stdΩ 2 0 :=
  (locChainArg_lt_thetaSup_two_one d k).2

theorem locChain_lt_oneInf (d k : ℕ) : locChain d k < oneInf stdΩ :=
  (locChain_lt_thetaSup_two d k).trans (thetaSup_lt_oneInf 1)

theorem locChain_isTheta0 (d k : ℕ) : IsTheta0 stdΩ (locChain d k) := by
  have hlt1 : locChain d k < Ω₁ :=
    (locChain_lt_thetaSup_two d k).trans (thetaSup_lt stdLadder (by omega))
  refine ⟨(TLim_zero_iff_lt_oneInf stdLadder hlt1).2 (locChain_lt_oneInf d k), ?_, ?_, hlt1⟩
  · rw [locChain_eq]; exact thetaLim_principal stdLadder 0 _
  · rw [locChain_eq]; exact Omega_le_thetaLim stdLadder 0 _

theorem arg0_locChain (d k : ℕ) : arg0 stdΩ (locChain d k) = locChainArg d k := by
  rw [locChain_eq]
  exact arg0_thetaLim stdLadder (locChainArg_lt_thetaLimSup d k)

theorem lvl_locChain (d k : ℕ) (hk : k ≤ d) :
    lvl stdΩ 0 (arg0 stdΩ (locChain d k)) = Ω₁ * ((d + 1 - k : ℕ) : O) := by
  rw [arg0_locChain]
  cases k with
  | zero =>
    have h := (lvl_split stdLadder (m := 0) (Δ := Ω₁ * ((d + 1 : ℕ) : O)) (η := 0)
      (dvd_mul_right _ _) (stdLadder.pos 1)).1
    simpa [locChainArg] using h
  | succ k =>
    have hlt1 : locChain d k < Ω₁ := (locChain_isTheta0 d k).2.2.2
    have h := (lvl_split stdLadder (m := 0) (Δ := Ω₁ * ((d - k : ℕ) : O)) (η := locChain d k)
      (dvd_mul_right _ _) hlt1).1
    have hsub : d + 1 - (k + 1) = d - k := by omega
    simpa [locChainArg, hsub] using h

theorem one_lt_locChain (d k : ℕ) (hk : k ≤ d) : (1 : O) < locChain d k := by
  have hne : argD stdΩ (locChain d k) ≠ 0 := by
    unfold argD
    rw [lvl_locChain d k hk]
    have hpos : (0 : O) < ((d + 1 - k : ℕ) : O) := by
      exact_mod_cast (show 0 < d + 1 - k by omega)
    exact mul_ne_zero (stdLadder.pos 1).ne' hpos.ne'
  have h := (eps_of_argD_ne_zero stdLadder (locChain_isTheta0 d k) hne).2
  simpa [stdΩ_zero] using h

theorem locChainArg_strictAnti {d i j : ℕ} (hij : i < j) (hj : j ≤ d) :
    locChainArg d j < locChainArg d i := by
  have hli : lvl stdΩ 0 (locChainArg d i) = Ω₁ * ((d + 1 - i : ℕ) : O) := by
    rw [← arg0_locChain]; exact lvl_locChain d i (by omega)
  have hlj : lvl stdΩ 0 (locChainArg d j) = Ω₁ * ((d + 1 - j : ℕ) : O) := by
    rw [← arg0_locChain]; exact lvl_locChain d j hj
  have hmodj : locChainArg d j % Ω₁ < Ω₁ := Ordinal.mod_lt _ (stdLadder.pos 1).ne'
  calc locChainArg d j
      = lvl stdΩ 0 (locChainArg d j) + locChainArg d j % Ω₁ := (lvl_add_mod 0 _).symm
    _ = Ω₁ * ((d + 1 - j : ℕ) : O) + locChainArg d j % Ω₁ := by rw [hlj]
    _ < Ω₁ * ((d + 1 - j : ℕ) : O) + Ω₁ := (add_lt_add_iff_left _).2 hmodj
    _ = Ω₁ * (((d + 1 - j + 1 : ℕ) : O)) := by rw [Nat.cast_succ, mul_add_one]
    _ ≤ Ω₁ * ((d + 1 - i : ℕ) : O) := by
        apply mul_le_mul_right
        exact Nat.cast_le.2 (by omega)
    _ = lvl stdΩ 0 (locChainArg d i) := hli.symm
    _ ≤ locChainArg d i := by
        conv_rhs => rw [← lvl_add_mod (Ω := stdΩ) 0 (locChainArg d i)]
        exact le_self_add

theorem locChain_step_lt (d k : ℕ) : locChain d k < locChain d (k + 1) := by
  have hlt1 : locChain d k < Ω₁ := (locChain_isTheta0 d k).2.2.2
  have hmod : locChainArg d (k + 1) % Ω₁ = locChain d k :=
    (lvl_split stdLadder (m := 0) (Δ := Ω₁ * ((d - k : ℕ) : O)) (η := locChain d k)
      (dvd_mul_right _ _) hlt1).2
  rw [locChain_eq d (k + 1), ← hmod]
  exact mod_lt_thetaLim stdLadder (locChainArg_lt_thetaLimSup d (k + 1))

theorem locChain_strictMono {d i j : ℕ} (hij : i < j) :
    locChain d i < locChain d j := by
  induction j, hij using Nat.le_induction with
  | base => exact locChain_step_lt d i
  | succ k _ ih => exact ih.trans (locChain_step_lt d k)

/-- Exact `PSet` of `locChain d k` (`k ≤ d`):
`PSet stdΩ 0 0 (locChain d k) = {locChain d j | j ≤ k}`. -/
theorem PSet_locChain_eq (d k : ℕ) (hk : k ≤ d) :
    PSet stdΩ 0 0 (locChain d k) = {γ | ∃ j ≤ k, γ = locChain d j} := by
  induction k with
  | zero =>
    ext γ
    constructor
    · rintro ⟨hsub, _, h1, hlt1⟩
      rw [locChain_eq d 0] at hsub
      rcases Sub.app_cases stdLadder hsub (locChainArg_lt_thetaLimSup d 0) with rfl | ⟨_, hs'⟩
      · exact ⟨0, le_rfl, rfl⟩
      · exfalso
        have hpos : 0 < γ := zero_lt_one.trans_le (stdΩ_zero ▸ h1)
        exact not_sub_Omega_one_mul_nat hpos hlt1 hs'
    · rintro ⟨j, hj, rfl⟩
      obtain rfl : j = 0 := Nat.le_zero.1 hj
      exact (locChain_isTheta0 d 0).self_mem
  | succ k ih =>
    have hkle : k ≤ d := by omega
    have ihk := ih hkle
    ext γ
    constructor
    · rintro ⟨hsub, hP, h1, hlt1⟩
      rw [locChain_eq d (k + 1)] at hsub
      rcases Sub.app_cases stdLadder hsub (locChainArg_lt_thetaLimSup d (k + 1)) with rfl | ⟨_, hs'⟩
      · exact ⟨k + 1, le_rfl, rfl⟩
      · rcases Sub.add_cases stdLadder hs' with rfl | hleft | hright
        · exfalso
          have h1le : (1 : O) ≤ ((d - k : ℕ) : O) := by
            exact_mod_cast (show 1 ≤ d - k by omega)
          have hmul1 : Ω₁ ≤ Ω₁ * ((d - k : ℕ) : O) := by
            simpa only [mul_one] using mul_le_mul_right h1le Ω₁
          exact hlt1.not_ge (hmul1.trans le_self_add)
        · exfalso
          have hpos : 0 < γ := zero_lt_one.trans_le (stdΩ_zero ▸ h1)
          exact not_sub_Omega_one_mul_nat hpos hlt1 hleft
        · have hmem : γ ∈ PSet stdΩ 0 0 (locChain d k) := ⟨hright, hP, h1, hlt1⟩
          rw [ihk] at hmem
          obtain ⟨j, hj, rfl⟩ := hmem
          exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact (locChain_isTheta0 d (k + 1)).self_mem
      · have hmem : locChain d j ∈ PSet stdΩ 0 0 (locChain d k) := by
          rw [ihk]; exact ⟨j, Nat.lt_succ_iff.1 hlt, rfl⟩
        refine ⟨?_, hmem.2⟩
        have hs1 : Sub stdΩ 0 (locChain d j) (locChainArg d (k + 1)) := by
          have hP := (locChain_isTheta0 d k).2.1
          have hne : locChain d k ≠ 0 :=
            (zero_lt_one.trans_le (stdΩ_zero ▸ (locChain_isTheta0 d k).2.2.1)).ne'
          obtain ⟨c, hc⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hP).resolve_left hne
          change (ω : O) ^ c = locChain d k at hc
          have hlt1 : locChain d k < Ω₁ := (locChain_isTheta0 d k).2.2.2
          have hmod : locChainArg d (k + 1) % Ω₁ = locChain d k :=
            (lvl_split stdLadder (m := 0) (Δ := Ω₁ * ((d - k : ℕ) : O)) (η := locChain d k)
              (dvd_mul_right _ _) hlt1).2
          have hsum : Summand c (locChainArg d (k + 1)) :=
            (summand_split stdLadder (m := 1)).2 (by rw [hmod, ← hc]; exact summand_opow_self c)
          exact Sub.of_summand hsum (by rw [hc]; exact hmem.1)
        rw [locChain_eq d (k + 1)]
        exact Sub.app (Nat.zero_le 0) (locChainArg_lt_thetaLimSup d (k + 1)) hs1

/-- Top element of the length-`(d + 1)` descending-level localization chain. -/
noncomputable def locChainTop (d : ℕ) : O := locChain d d

theorem locChainTop_isTheta0 (d : ℕ) : IsTheta0 stdΩ (locChainTop d) :=
  locChain_isTheta0 d d

theorem locChainTop_lt_thetaSup_two (d : ℕ) : locChainTop d < thetaSup stdΩ 2 0 :=
  locChain_lt_thetaSup_two d d

theorem locChainTop_lt_oneInf (d : ℕ) : locChainTop d < oneInf stdΩ :=
  locChain_lt_oneInf d d

theorem loc_locChainTop (d : ℕ) : ∀ i ≤ d, loc stdΩ (locChainTop d) (i + 1) = locChain d i := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0lt : loc stdΩ (locChainTop d) 0 < locChainTop d := by
      rw [loc_zero, stdΩ_zero]
      exact one_lt_locChain d d le_rfl
    rw [loc_succ_of_lt h0lt]
    have hspec := locNext_spec stdLadder (locChainTop_isTheta0 d) h0lt
    have hmem : locNext stdΩ (locChainTop d) (loc stdΩ (locChainTop d) 0) ∈
        PSet stdΩ 0 0 (locChain d d) := hspec.1
    rw [PSet_locChain_eq d d le_rfl] at hmem
    obtain ⟨j, hjd, hj_eq⟩ := hmem
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hj_eq
    · exfalso
      have h0mem : locChain d 0 ∈ PSet stdΩ 0 0 (locChain d d) := by
        rw [PSet_locChain_eq d d le_rfl]; exact ⟨0, Nat.zero_le d, rfl⟩
      have h0gt : loc stdΩ (locChainTop d) 0 < locChain d 0 := by
        rw [loc_zero, stdΩ_zero]; exact one_lt_locChain d 0 (Nat.zero_le d)
      have hle := hspec.2.2 (locChain d 0) h0mem h0gt
      rw [hj_eq, arg0_locChain, arg0_locChain] at hle
      exact (locChainArg_strictAnti hjpos hjd).not_ge hle
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hlt : loc stdΩ (locChainTop d) (i + 1) < locChainTop d := by
      rw [hprev]
      exact locChain_strictMono (by omega)
    rw [loc_succ_of_lt hlt]
    have hspec := locNext_spec stdLadder (locChainTop_isTheta0 d) hlt
    have hmem : locNext stdΩ (locChainTop d) (loc stdΩ (locChainTop d) (i + 1)) ∈
        PSet stdΩ 0 0 (locChain d d) := hspec.1
    rw [PSet_locChain_eq d d le_rfl] at hmem
    obtain ⟨j, hjd, hj_eq⟩ := hmem
    have hj_gt : i < j := by
      by_contra hle
      push Not at hle
      have hge : locChain d j ≤ locChain d i := by
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
        · exact le_rfl
        · exact (locChain_strictMono hlt').le
      have hgt := hspec.2.1
      rw [hj_eq, hprev] at hgt
      exact hgt.not_ge hge
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj_gt) with rfl | hjgt'
    · exact hj_eq
    · exfalso
      have himem : locChain d (i + 1) ∈ PSet stdΩ 0 0 (locChain d d) := by
        rw [PSet_locChain_eq d d le_rfl]; exact ⟨i + 1, hi, rfl⟩
      have higt : loc stdΩ (locChainTop d) (i + 1) < locChain d (i + 1) := by
        rw [hprev]; exact locChain_step_lt d i
      have hle := hspec.2.2 (locChain d (i + 1)) himem higt
      rw [hj_eq, arg0_locChain, arg0_locChain] at hle
      exact (locChainArg_strictAnti hjgt' hjd).not_ge hle

/-- **Uniform-in-`d` exact localization chain length (Carlson–Wilken 2012 Cor. 7.14 side)**:
for every `d : ℕ`, `locChainTop d < thetaSup stdΩ 2 0 < oneInf stdΩ` has exact
`τ`-localization length `d + 1`, with strictly decreasing fixed-point levels
`Ω₁ · (d + 1) > Ω₁ · d > ⋯ > Ω₁ · 1`. -/
theorem locLen_locChainTop (d : ℕ) : locLen stdΩ (locChainTop d) = d + 1 := by
  unfold locLen
  have hmem : d + 1 ∈ {i | loc stdΩ (locChainTop d) i = locChainTop d} :=
    loc_locChainTop d d le_rfl
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · by_contra hlt
    push Not at hlt
    have hm_eq : loc stdΩ (locChainTop d)
        (sInf {i | loc stdΩ (locChainTop d) i = locChainTop d}) = locChainTop d :=
      Nat.sInf_mem ⟨d + 1, hmem⟩
    generalize hm : sInf {i | loc stdΩ (locChainTop d) i = locChainTop d} = m at hlt hm_eq
    cases m with
    | zero =>
      rw [loc_zero, stdΩ_zero] at hm_eq
      exact (one_lt_locChain d d le_rfl).ne hm_eq
    | succ k =>
      have hk : k < d := Nat.lt_of_succ_lt_succ hlt
      rw [loc_locChainTop d k hk.le] at hm_eq
      exact (locChain_strictMono hk).ne hm_eq

/-- Packaged uniform-in-`d` localization chain existence below `thetaSup stdΩ 2 0`. -/
theorem exists_locChain_of_length (d : ℕ) :
    ∃ α < thetaSup stdΩ 2 0,
      IsTheta0 stdΩ α ∧
      locLen stdΩ α = d + 1 ∧
      StrictMono (fun i : Fin (d + 2) => loc stdΩ α i.1) ∧
      (∀ i : Fin d,
        lvl stdΩ 0 (arg0 stdΩ (loc stdΩ α (i.1 + 2))) <
          lvl stdΩ 0 (arg0 stdΩ (loc stdΩ α (i.1 + 1)))) := by
  refine ⟨locChainTop d, locChainTop_lt_thetaSup_two d, locChainTop_isTheta0 d,
    locLen_locChainTop d, ?_, ?_⟩
  · intro i j hij
    exact loc_strictMono stdLadder (locChainTop_isTheta0 d) hij
      (by rw [locLen_locChainTop]; exact Nat.le_of_lt_succ j.isLt)
  · intro i
    have hi : i.1 < d := i.isLt
    rw [loc_locChainTop d (i.1 + 1) (by omega), loc_locChainTop d i.1 (by omega),
      lvl_locChain d (i.1 + 1) (by omega), lvl_locChain d i.1 (by omega)]
    exact (isNormal_mul_right (stdLadder.pos 1)).strictMono (Nat.cast_lt.2 (by omega))

/-! ### 3. Exact pure-`R₂` calibration of the base `<₂`-chain `chainValue 2` -/

/-- Exact pure-`R₂` evaluation of the base two-point `<₂`-chain value:
`chainValue 2 = ε_ 0 * (ω + 1)`. -/
theorem chainValue_two_eq : chainValue 2 = ε_ 0 * (ω + 1) := by
  have hR : presents (· ≤ 2) false RnWilken313.rows := RnWilken313.presents_rows
  have hspec := chainValue_spec hR (by decide : 0 < 2)
  apply le_antisymm
  · -- Upper bound: exhibit the 2-point `<₂`-chain `[ε_ 0 * ω, ε_ 0 * (ω + 1)]`.
    let f : Fin (size (chainCode 2)) → O := fun i =>
      if i.1 = 0 then ε_ 0 * ω else ε_ 0 * (ω + 1)
    have hsz : size (chainCode 2) = 2 := chainCode_size 2
    have hlt_pair : ε_ 0 * ω < ε_ 0 * (ω + 1) := by
      rw [mul_add_one]
      exact lt_add_of_pos_right _ (epsilon_pos 0)
    have hf_mono : StrictMono f := by
      intro i j hij
      have hi : i.1 < 2 := calc i.1 < size (chainCode 2) := i.isLt
        _ = 2 := hsz
      have hj : j.1 < 2 := calc j.1 < size (chainCode 2) := j.isLt
        _ = 2 := hsz
      have hij' : i.1 < j.1 := hij
      have hi0 : i.1 = 0 := by omega
      have hj1 : j.1 ≠ 0 := by omega
      simp only [f, if_pos hi0, if_neg hj1]
      exact hlt_pair
    have hf_cov : covers RnWilken313.rows 2 (chainCode 2) f := by
      refine ⟨hf_mono, ?_⟩
      intro k hk i j hij
      have hi : i.1 < 2 := calc i.1 < size (chainCode 2) := i.isLt
        _ = 2 := hsz
      have hj : j.1 < 2 := calc j.1 < size (chainCode 2) := j.isLt
        _ = 2 := hsz
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · have hle : i.1 ≤ j.1 := by simpa [rel] using hij
        exact (hR.1 _ _).mpr (hf_mono.monotone hle)
      · have hle : i ≤ j := (chainCode_first hi hj).mp hij
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
        · have hlt' : i.1 < j.1 := hlt
          have hi0 : i.1 = 0 := by omega
          have hj1 : j.1 ≠ 0 := by omega
          simp only [f, if_pos hi0, if_neg hj1]
          have hw := firstPair_witness_of_presents hR
          rw [← mul_add_one] at hw
          exact RnSerialCalibration.rows2_rows1 hR hw
      · have hle : i ≤ j := (chainCode_second hi hj).mp hij
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
        · have hlt' : i.1 < j.1 := hlt
          have hi0 : i.1 = 0 := by omega
          have hj1 : j.1 ≠ 0 := by omega
          simp only [f, if_pos hi0, if_neg hj1]
          have hw := firstPair_witness_of_presents hR
          rwa [← mul_add_one] at hw
    have htop : IsGreatest (Set.range f) (ε_ 0 * (ω + 1)) := by
      refine ⟨⟨⟨1, by omega⟩, by simp [f]⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      by_cases hi0 : i.1 = 0
      · simp only [f, if_pos hi0]; exact hlt_pair.le
      · simp only [f, if_neg hi0]; exact le_rfl
    exact hspec.2 ⟨f, hf_cov, htop⟩
  · -- Lower bound: any cover of `chainCode 2` gives a proper `<₂`-pair, so top ≥ `firstTarget`.
    obtain ⟨f, hf_cov, hf_top⟩ := hspec.1
    have hsz : size (chainCode 2) = 2 := chainCode_size 2
    let i0 : Fin (size (chainCode 2)) := ⟨0, by omega⟩
    let i1 : Fin (size (chainCode 2)) := ⟨1, by omega⟩
    have hlt : f i0 < f i1 := hf_cov.1 (show (0 : ℕ) < 1 by omega)
    have h2 : RnWilken313.rows 2 (f i0) (f i1) :=
      hf_cov.2 2 le_rfl i0 i1 ((chainCode_second (by omega) (by omega)).mpr (show (0 : ℕ) ≤ 1 by omega))
    have hft : firstTarget RnWilken313.rows ≤ f i1 := firstTarget_le hlt h2
    rw [firstTarget_eq_epsilon_mul_omega_succ hR] at hft
    exact hft.trans (hf_top.2 ⟨i1, rfl⟩)

theorem chainValue_two_lt_eps_one : chainValue 2 < ε_ 1 := by
  rw [chainValue_two_eq, mul_add_one]
  have h1 : ε_ 0 < ε_ 1 := by
    rw [epsilon_eq_deriv, epsilon_eq_deriv]
    exact (isNormal_deriv _).strictMono zero_lt_one
  have hlim : Order.IsSuccLimit (ε_ 1) := by
    rw [← omega0_opow_epsilon 1]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos 1).ne'
  have hP : IsPrincipal (· + ·) (ε_ 1) := by
    rw [← omega0_opow_epsilon 1]
    exact isPrincipal_add_omega0_opow _
  have hmul : ε_ 0 * ω < ε_ 1 := by
    have heq : ε_ 0 * ω = (ω : O) ^ (ε_ 0 + 1) := by
      rw [Ordinal.opow_add, Ordinal.opow_one, omega0_opow_epsilon 0]
    rw [heq, ← omega0_opow_epsilon 1]
    exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 (hlim.add_one_lt h1)
  exact hP hmul h1

/-- Base case (`d = 0`) of the uniform `HEIGHT` `Rich` obligation:
`chainValue 2 < ε_ 1 = theta stdΩ 2 0 (Ω₁ + 1) < thetaSup stdΩ 2 0`. -/
theorem chainValue_two_lt_thetaSup_two : chainValue 2 < thetaSup stdΩ 2 0 := by
  have h1lt_eps0 : (1 : O) < ε_ 0 :=
    one_lt_omega0.trans (omega0_lt_epsilon 0)
  have heps1 : ε_ 1 = theta stdΩ 2 0 (Ω₁ + 1) :=
    (theta_std_two_zero_Omega1_add_eq_eps (α := 1) h1lt_eps0).symm
  have harg : Ω₁ + 1 < thetaSup stdΩ 2 1 := by
    have hP21 : IsPrincipal (· + ·) (thetaSup stdΩ 2 1) := by
      rw [thetaSup_eq_nest stdLadder (by omega)]
      exact nest_isPrincipal
    have hΩ1 : Ω₁ < thetaSup stdΩ 2 1 := Omega_lt_thetaSup_top stdLadder 1
    exact hP21 hΩ1 ((stdLadder.one_lt 0).trans hΩ1)
  have hT20 : T stdΩ 2 0 (theta stdΩ 2 0 (Ω₁ + 1)) := by
    have hΩ1T : T stdΩ 2 0 Ω₁ := by
      simpa using T_two_zero_Omega_one_mul_nat 1
    have h1T : T stdΩ 2 0 (1 : O) := by
      have h0 := Hull.self (Ω := stdΩ) (n := 2) (m := 0) (H := theta stdΩ 2)
        (g := theta stdΩ 2 0) (α := Ω₂) (β := 0) (ξ := 0) (stdLadder.pos 2) (Hull.zero_mem stdLadder)
      rwa [std_theta_zero (by omega)] at h0
    exact Hull.self (harg.trans (thetaSup_lt stdLadder (by omega))) (Hull.add hΩ1T h1T)
  have hlt1 : theta stdΩ 2 0 (Ω₁ + 1) < Ω₁ := by
    rw [← heps1]
    exact HeightThetaTwoLevel.epsilon_lt_stdΩ_one 1 (stdLadder.one_lt 0)
  have hlt2 : theta stdΩ 2 0 (Ω₁ + 1) < thetaSup stdΩ 2 0 :=
    (T_iff_lt_thetaSup stdLadder (by omega) hlt1).1 hT20
  exact chainValue_two_lt_eps_one.trans (heps1 ▸ hlt2)

theorem chainValue_two_lt_oneInf : chainValue 2 < oneInf stdΩ :=
  chainValue_two_lt_thetaSup_two.trans (thetaSup_lt_oneInf 1)

/-! ### 4. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaSqPlus2 : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero), by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩
private def nOmegaPowOmegaSq : NONote := ⟨.oadd nOmegaSq.val 1 .zero, by decide⟩
private def nOmegaPowOmegaSqEnd : NONote :=
  ⟨.oadd nOmegaSq.val 1 (.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero)), by decide⟩

theorem r1calc_endpoint_omega_sq :
    endpoint nOmegaSq.val = nOmegaSqPlus2.val := by decide

theorem r1calc_interval_omega_sq :
    intervalCheck nOmegaSq nOmegaSqPlus2 = true := by decide

theorem r1calc_endpoint_omega_pow_omega :
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide

theorem r1calc_interval_omega_pow_omega :
    intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by decide

theorem r1calc_endpoint_omega_pow_omega_sq :
    endpoint nOmegaPowOmegaSq.val = nOmegaPowOmegaSqEnd.val := by decide

theorem r1calc_interval_omega_pow_omega_sq :
    intervalCheck nOmegaPowOmegaSq nOmegaPowOmegaSqEnd = true := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightTowerLocChains

#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.thetaSup_eq_thetaLim_nest
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.thetaSup_isTheta0
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.arg0_thetaSup
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.argD_thetaSup
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.argE_thetaSup
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.isEps_thetaSup
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.isEps_oneInf
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.PSet_thetaSup_eq_singleton
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.loc_thetaSup_one
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.locLen_thetaSup_eq_one
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.PSet_locChain_eq
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.loc_locChainTop
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.locLen_locChainTop
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.exists_locChain_of_length
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.chainValue_two_eq
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.chainValue_two_lt_eps_one
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.chainValue_two_lt_thetaSup_two
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.chainValue_two_lt_oneInf
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.r1calc_endpoint_omega_sq
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.r1calc_interval_omega_sq
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.r1calc_endpoint_omega_pow_omega
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.r1calc_interval_omega_pow_omega
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.r1calc_endpoint_omega_pow_omega_sq
#print axioms LogicUnity.CrossRepo.HeightTowerLocChains.r1calc_interval_omega_pow_omega_sq

