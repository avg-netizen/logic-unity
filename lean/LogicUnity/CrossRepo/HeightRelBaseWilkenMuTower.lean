import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import R1Calculator

/-!
# HEIGHT (`C = W`): General Relative-Base Wilken `muBase τ` Tower Characterization (`relTowerID τ n`) and Exact Iterated `muBase` Descent

Advances `ROADMAP.md` Queue 1 (**HEIGHT**, `C = W`, `Rich` and `Stops`) by generalizing
`HeightRichWilkenMuTowerExact` (`A-R1581`) from base `τ = 1` to **every Wilken base `τ ∈ E₁`**
(`τ = 1 ∨ IsEps τ`), providing the exact Wilken-side counterpart of `RelativeMuFirstLevel` at
level `n = 0` and all higher relative tower levels `n : ℕ`.

All theorems in Sections 1–4 and 6 are **unconditional** in Wilken's arithmetic (`Wilken2021`);
Section 5 provides a clean abstract comparison bridge for any function `f : O → O` (explicitly
conditional on matching `f` with `muBase τ`).

1. **General-ladder (`L : Ladder Ω`) tower, epsilon closure, trivial localization, and `arg0` bound:**
   - `nest_lt_thetaLimSup_of_ladder`, `thetaSup_eq_thetaLim_nest_of_ladder`,
     `thetaSup_lt_oneInf_of_ladder`, `isEps_thetaSup_of_ladder`, `isEps_oneInf_of_ladder`.
   - `not_sub_nest_of_lt_Omega_one_of_ladder`, `PSet_thetaSup_eq_singleton_of_ladder`,
     `locLen_thetaSup_eq_one_of_ladder`.
   - `arg0_lt_nest_of_lt_thetaSup_of_ladder`: for any `L : Ladder Ω`, `n : ℕ`, and epsilon `α`
     with `Ω 0 ≤ α < thetaSup Ω (n + 1) 0`, `arg0 Ω α < nest Ω (n + 1) 1`.

2. **General relative-base tower `relTowerID τ n := thetaSup (baseΩ τ) (n + 1) 0` for all `τ ∈ E₁`:**
   - `relTowerID_one_eq_towerID`, `relTowerID_zero_of_eps` (`relTowerID α 0 = nextEps α` for
     `IsEps α`), `isEps_relTowerID`, `lt_relTowerID`, `relTowerID_strictMono`,
     `relTowerID_lt_infOp`, `iSup_relTowerID_eq_infOp`, `isEps_infOp`.

3. **Exact relative-base `muBase τ` evaluation, sub-threshold bound, and `IsLeast` characterization:**
   - `muBase_relTowerID_zero`: `muBase τ (relTowerID τ 0) = ω` for every `τ ∈ E₁`
     (in particular `muBase_nextEps_eq_omega`: `muBase α (nextEps α) = ω` for every epsilon `α`).
   - `muBase_relTowerID_succ`: `muBase τ (relTowerID τ (n + 1)) = relTowerID (relTowerID τ (n + 1)) n`
     for every `τ ∈ E₁` and `n : ℕ` (in particular `muBase_relTowerID_one`:
     `muBase τ (relTowerID τ 1) = nextEps (relTowerID τ 1)`).
   - `nextEps_lt_muBase_relTowerID_succ_succ`: for all `τ ∈ E₁` and `n : ℕ`,
     `nextEps (relTowerID τ (n + 2)) < muBase τ (relTowerID τ (n + 2)) < alphaPlus (baseΩ τ) (relTowerID τ (n + 2))`.
   - `muBase_lt_relTowerID_of_lt`: for all `τ ∈ E₁`, `n : ℕ`, and epsilon `α ∈ (τ, relTowerID τ (n + 1))`,
     `muBase τ α < relTowerID α n` (and at `n = 0`, `muBase τ α < nextEps α`).
   - **`relTowerID_succ_isLeast_muBase`** and **`relTowerID_one_isLeast_muBase_nextEps`**:
     for every `τ ∈ E₁` and `n : ℕ`, `relTowerID τ (n + 1)` is the exact least epsilon
     `α ∈ (τ, infOp τ)` with `relTowerID α n ≤ muBase τ α` (and at `n = 0`, `nextEps α ≤ muBase τ α`).

4. **Exact `(n + 1)`-step iterated `muBase` descent chain (`muDescentPair` / `muDescentBase` / `muDescentVal`):**
   - Starting from `(τ, relTowerID τ n)`, iterating `(b, v) ↦ (v, muBase b v)` stays strictly
     ascending in the base, hits `relTowerID (muDescentBase τ (relTowerID τ n) k) (n - k)` at
     every step `k ≤ n`, and terminates at `ω` at step `n + 1` (`muDescentVal_relTowerID_terminates`).

5. **Abstract relative-base `muBase τ` comparison bridge (`isLeast_relTowerID_succ_of_muBase_match`,
   `isLeast_relTowerID_one_of_muBase_match`).**

6. **`R1Calculator` kernel checks (`by decide`) below `ε₀`.**
-/

namespace LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower

open Classical Ordinal Set
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.DotWilkenHeight (towerID towerID_eq_thetaSup)
open LogicUnity.CrossRepo.DotWilkenHeightTowerDescent
  (nest_epsilon_generic chi_nest_zero iota_nest_shift_rel mu_nest_descends)
open LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact (thetaSup_baseΩ_one_eq_nextEps)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. General-ladder (`L : Ladder Ω`) tower, epsilon closure, trivial localization, and `arg0` bound -/

section GeneralLadderTower

variable {Ω : ℕ → O} (L : Ladder Ω)
include L

theorem nest_lt_thetaLimSup_of_ladder {n m : ℕ} (hmn : m ≤ n) :
    nest Ω n m < thetaLimSup Ω m := by
  have h1 : nest Ω n m = bigTheta Ω (n + 1) 1 m := nest_eq L hmn
  have h2 : bigTheta Ω (n + 1) 1 m < thetaSup Ω (n + 1) m :=
    lt_thetaSup L (Nat.lt_succ_of_le hmn) 1
  have h3 : thetaSup Ω (n + 1) m ≤ thetaLimSup Ω m := by
    unfold thetaLimSup
    have hidx : (n - m) + m + 1 = n + 1 := by omega
    have h := Ordinal.le_iSup (fun d : ℕ => thetaSup Ω (d + m + 1) m) (n - m)
    simpa only [hidx] using h
  exact (h1 ▸ h2).trans_le h3

theorem thetaSup_eq_thetaLim_nest_of_ladder (n : ℕ) :
    thetaSup Ω (n + 1) 0 = thetaLim Ω 0 (nest Ω (n + 1) 1) := by
  rw [thetaSup_eq_nest L (Nat.succ_pos n)]
  rw [nest, if_pos (Nat.succ_pos n)]

theorem thetaSup_lt_oneInf_of_ladder (n : ℕ) :
    thetaSup Ω (n + 1) 0 < oneInf Ω :=
  (thetaSup_lt_succ L (Nat.succ_pos n)).trans_le
    (Ordinal.le_iSup (fun k => thetaSup Ω (k + 1) 0) (n + 1))

theorem isEps_thetaSup_of_ladder (n : ℕ) :
    IsEps (thetaSup Ω (n + 1) 0) := by
  rw [thetaSup_eq_nest L (Nat.succ_pos n)]
  exact (nest_epsilon_generic L (Nat.succ_pos n)).1

theorem Omega_zero_lt_thetaSup_of_ladder (n : ℕ) :
    Ω 0 < thetaSup Ω (n + 1) 0 := by
  rw [thetaSup_eq_nest L (Nat.succ_pos n)]
  exact (nest_epsilon_generic L (Nat.succ_pos n)).2

theorem thetaSup_isTheta0_of_ladder (n : ℕ) :
    IsTheta0 Ω (thetaSup Ω (n + 1) 0) := by
  have hlt1 : thetaSup Ω (n + 1) 0 < Ω 1 := thetaSup_lt L (Nat.succ_pos n)
  have hT : TLim Ω 0 (thetaSup Ω (n + 1) 0) :=
    (TLim_zero_iff_lt_oneInf L hlt1).2 (thetaSup_lt_oneInf_of_ladder L n)
  have hP : IsPrincipal (· + ·) (thetaSup Ω (n + 1) 0) :=
    principal_of_eps (isEps_thetaSup_of_ladder L n)
  have hge : Ω 0 ≤ thetaSup Ω (n + 1) 0 := (Omega_zero_lt_thetaSup_of_ladder L n).le
  exact ⟨hT, hP, hge, hlt1⟩

theorem arg0_thetaSup_of_ladder (n : ℕ) :
    arg0 Ω (thetaSup Ω (n + 1) 0) = nest Ω (n + 1) 1 := by
  rw [thetaSup_eq_thetaLim_nest_of_ladder L]
  exact arg0_thetaLim L (nest_lt_thetaLimSup_of_ladder L (by omega))

/-- Unconditional epsilon closure of `oneInf Ω` for every ladder `L : Ladder Ω`. -/
theorem isEps_oneInf_of_ladder : IsEps (oneInf Ω) := by
  have h0lt : (0 : O) < oneInf Ω :=
    (L.pos 0).trans ((Omega_zero_lt_thetaSup_of_ladder L 0).trans (thetaSup_lt_oneInf_of_ladder L 0))
  have hlim : Order.IsSuccLimit (oneInf Ω) := by
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨h0lt.ne', fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx.lt
    have hpos_n : (0 : O) < thetaSup Ω (n + 1) 0 :=
      (L.pos 0).trans (Omega_zero_lt_thetaSup_of_ladder L n)
    have hlim_n : Order.IsSuccLimit (thetaSup Ω (n + 1) 0) := by
      rw [← isEps_thetaSup_of_ladder L n]
      exact isSuccLimit_opow_left isSuccLimit_omega0 hpos_n.ne'
    exact hx.2 (lt_add_one x) ((hlim_n.add_one_lt hn).trans (thetaSup_lt_oneInf_of_ladder L n))
  apply le_antisymm
  · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
    refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
    calc (ω : O) ^ x ≤ (ω : O) ^ thetaSup Ω (n + 1) 0 :=
          Ordinal.opow_le_opow_right omega0_pos hn.le
      _ = thetaSup Ω (n + 1) 0 := isEps_thetaSup_of_ladder L n
      _ ≤ oneInf Ω := Ordinal.le_iSup (fun k => thetaSup Ω (k + 1) 0) n
  · exact (isNormal_opow one_lt_omega0).strictMono.le_apply

omit L in
private theorem sub_zero_of_sub_one_of_ladder {γ x : O} (h : Sub Ω 1 γ x) : Sub Ω 0 γ x := by
  induction h with
  | refl => exact Sub.refl
  | summand h1 h2 _ ih => exact Sub.summand h1 h2 ih
  | app hk hlt _ ih => exact Sub.app (Nat.zero_le _) hlt ih

private theorem not_sub_zero_of_pos_of_ladder {γ : O} (hγ : 0 < γ) : ¬ Sub Ω 0 γ 0 := by
  intro h
  have hle : ∀ x, Sub Ω 0 γ x → x = 0 → γ ≤ 0 := by
    intro x hs
    induction hs with
    | refl => intro hx; exact hx.le
    | summand he _ _ _ =>
      intro hx
      subst hx
      exact absurd (summand_le he) (not_le.2 (Ordinal.opow_pos _ omega0_pos))
    | app _ _ _ _ =>
      intro hx
      exact absurd hx (thetaLim_pos L _ _).ne'
  exact hγ.not_ge (hle 0 h rfl)

/-- No ordinal in `(0, Ω 1)` is a `Sub Ω 0`-subterm of `nest Ω n m` for `1 ≤ m ≤ n`. -/
theorem not_sub_nest_of_lt_Omega_one_of_ladder {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {γ : O} (hpos : 0 < γ) (hlt : γ < Ω 1) : ¬ Sub Ω 0 γ (nest Ω n m) := by
  suffices H : ∀ d m, 1 ≤ m → m + d = n → ¬ Sub Ω 0 γ (nest Ω n m) from
    H (n - m) m hm (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm' hmd hsub
    have heq : nest Ω n m = thetaLim Ω m 0 := by rw [nest, if_neg (by omega)]
    rw [heq] at hsub
    have h0dom : (0 : O) < thetaLimSup Ω (m + 1) :=
      (L.pos (m + 1)).trans (Omega_lt_thetaLimSup L m)
    rcases Sub.app_cases L hsub h0dom with rfl | ⟨_, hs0⟩
    · have hge : Ω 1 ≤ thetaLim Ω m 0 :=
        (L.strictMono.monotone hm').trans (Omega_le_thetaLim L m 0)
      exact hlt.not_ge hge
    · exact not_sub_zero_of_pos_of_ladder L hpos hs0
  | succ d ih =>
    intro m hm' hmd hsub
    have heq : nest Ω n m = thetaLim Ω m (nest Ω n (m + 1)) := by
      rw [nest, if_pos (by omega)]
    rw [heq] at hsub
    have hdom : nest Ω n (m + 1) < thetaLimSup Ω (m + 1) :=
      nest_lt_thetaLimSup_of_ladder L (by omega)
    rcases Sub.app_cases L hsub hdom with rfl | ⟨_, hs'⟩
    · have hge : Ω 1 ≤ thetaLim Ω m (nest Ω n (m + 1)) :=
        (L.strictMono.monotone hm').trans (Omega_le_thetaLim L m _)
      exact hlt.not_ge hge
    · exact ih (m + 1) (by omega) (by omega) hs'

/-- For every ladder `L : Ladder Ω` and `n : ℕ`, `PSet Ω 0 0 (thetaSup Ω (n + 1) 0)` is a singleton. -/
theorem PSet_thetaSup_eq_singleton_of_ladder (n : ℕ) :
    PSet Ω 0 0 (thetaSup Ω (n + 1) 0) = {thetaSup Ω (n + 1) 0} := by
  ext γ
  constructor
  · rintro ⟨hsub, _, hge, hlt1⟩
    rw [thetaSup_eq_thetaLim_nest_of_ladder L] at hsub ⊢
    rcases Sub.app_cases L hsub (nest_lt_thetaLimSup_of_ladder L (by omega)) with rfl | ⟨_, hs'⟩
    · rfl
    · exfalso
      have hpos : 0 < γ := (L.pos 0).trans_le hge
      exact not_sub_nest_of_lt_Omega_one_of_ladder L (by omega) (by omega) hpos hlt1 hs'
  · rintro rfl
    exact (thetaSup_isTheta0_of_ladder L n).self_mem

/-- Every tower level `thetaSup Ω (n + 1) 0` of any ladder `L : Ladder Ω` has trivial
localization length `1`. -/
theorem locLen_thetaSup_eq_one_of_ladder (n : ℕ) :
    locLen Ω (thetaSup Ω (n + 1) 0) = 1 := by
  have h0lt : loc Ω (thetaSup Ω (n + 1) 0) 0 < thetaSup Ω (n + 1) 0 := by
    rw [loc_zero]; exact Omega_zero_lt_thetaSup_of_ladder L n
  have hloc1 : loc Ω (thetaSup Ω (n + 1) 0) 1 = thetaSup Ω (n + 1) 0 := by
    rw [loc_succ_of_lt h0lt]
    have hmem := (locNext_spec L (thetaSup_isTheta0_of_ladder L n) h0lt).1
    rw [PSet_thetaSup_eq_singleton_of_ladder L] at hmem
    exact mem_singleton_iff.1 hmem
  unfold locLen
  have h1 : 1 ∈ {i | loc Ω (thetaSup Ω (n + 1) 0) i = thetaSup Ω (n + 1) 0} := hloc1
  have h0 : 0 ∉ {i | loc Ω (thetaSup Ω (n + 1) 0) i = thetaSup Ω (n + 1) 0} :=
    h0lt.ne
  exact le_antisymm (Nat.sInf_le h1) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hz => by
    have hmem := Nat.sInf_mem (⟨1, h1⟩ : {i | loc Ω (thetaSup Ω (n + 1) 0) i = thetaSup Ω (n + 1) 0}.Nonempty)
    rw [hz] at hmem
    exact h0 hmem))

/-- General-ladder `arg0` bound: for any epsilon `α` with `Ω 0 ≤ α < thetaSup Ω (n + 1) 0`,
`arg0 Ω α < nest Ω (n + 1) 1`. -/
theorem arg0_lt_nest_of_lt_thetaSup_of_ladder {n : ℕ} {α : O}
    (hα : IsEps α) (hlo : Ω 0 ≤ α) (hlt : α < thetaSup Ω (n + 1) 0) :
    arg0 Ω α < nest Ω (n + 1) 1 := by
  have hW : α < oneInf Ω := hlt.trans (thetaSup_lt_oneInf_of_ladder L n)
  have hT : IsTheta0 Ω α :=
    ⟨(TLim_zero_iff_lt_oneInf L (hW.trans (oneInf_lt L))).2 hW,
      principal_of_eps hα, hlo, hW.trans (oneInf_lt L)⟩
  obtain ⟨harg_lt, _, harg_eq⟩ := hT.spec L
  have hnest_lt : nest Ω (n + 1) 1 < thetaLimSup Ω 1 :=
    nest_lt_thetaLimSup_of_ladder L (by omega)
  have hlt' : thetaLim Ω 0 (arg0 Ω α) < thetaLim Ω 0 (nest Ω (n + 1) 1) := by
    rw [harg_eq, ← thetaSup_eq_thetaLim_nest_of_ladder L n]
    exact hlt
  rcases (thetaLim_lt_thetaLim_iff L harg_lt hnest_lt).1 hlt' with ⟨h1, _⟩ | h2
  · exact h1
  · exfalso
    have hT_nest : TLim Ω 1 (nest Ω (n + 1) 1) :=
      TLim_mono L
        (by simpa [arg0_thetaSup_of_ladder L] using
          ((thetaSup_isTheta0_of_ladder L n).spec L).2.1) 1 (by decide)
    have hstar0 : starLim Ω 0 (nest Ω (n + 1) 1) = 0 := by
      rcases starLim_mem L hT_nest with hz | hmem
      · exact hz
      · exfalso
        have hpos : (0 : O) < starLim Ω 0 (nest Ω (n + 1) 1) :=
          (L.pos 0).trans_le hmem.2.2.1
        exact not_sub_nest_of_lt_Omega_one_of_ladder L
          (n := n + 1) (m := 1) le_rfl (Nat.succ_le_succ (Nat.zero_le n))
          hpos hmem.2.2.2 (sub_zero_of_sub_one_of_ladder hmem.1)
    rw [harg_eq, hstar0] at h2
    exact (zero_lt_one.trans (one_lt_of_eps hα)).not_ge h2

end GeneralLadderTower

/-! ### 2. General relative-base Wilken tower `relTowerID τ n` for every `τ ∈ E₁` -/

section RelativeTowerID

/-- The `n`-th Wilken collapse level over base `τ`: `relTowerID τ n = thetaSup (baseΩ τ) (n + 1) 0`.
At `τ = 1` this is `towerID n`; at `n = 0` for epsilon `τ` this is `nextEps τ`. -/
noncomputable def relTowerID (τ : O) (n : ℕ) : O :=
  thetaSup (baseΩ τ) (n + 1) 0

theorem relTowerID_one_eq_towerID (n : ℕ) : relTowerID 1 n = towerID n := by
  unfold relTowerID
  rw [baseΩ_one, towerID_eq_thetaSup]

theorem relTowerID_zero_of_eps {τ : O} (hτ : IsEps τ) : relTowerID τ 0 = nextEps τ :=
  thetaSup_baseΩ_one_eq_nextEps hτ

theorem isEps_relTowerID {τ : O} (hτ : IsE1 τ) (n : ℕ) : IsEps (relTowerID τ n) :=
  isEps_thetaSup_of_ladder (baseLadder hτ) n

theorem isE1_relTowerID {τ : O} (hτ : IsE1 τ) (n : ℕ) : IsE1 (relTowerID τ n) :=
  .inr (isEps_relTowerID hτ n)

theorem lt_relTowerID {τ : O} (hτ : IsE1 τ) (n : ℕ) : τ < relTowerID τ n := by
  unfold relTowerID
  simpa only [baseΩ_zero] using Omega_zero_lt_thetaSup_of_ladder (baseLadder hτ) n

theorem relTowerID_strictMono {τ : O} (hτ : IsE1 τ) : StrictMono (relTowerID τ) :=
  strictMono_nat_of_lt_succ fun n => thetaSup_lt_succ (baseLadder hτ) (Nat.succ_pos n)

theorem relTowerID_lt_infOp {τ : O} (hτ : IsE1 τ) (n : ℕ) : relTowerID τ n < infOp τ :=
  thetaSup_lt_oneInf_of_ladder (baseLadder hτ) n

theorem iSup_relTowerID_eq_infOp (τ : O) : (⨆ n : ℕ, relTowerID τ n) = infOp τ := rfl

theorem isEps_infOp {τ : O} (hτ : IsE1 τ) : IsEps (infOp τ) :=
  isEps_oneInf_of_ladder (baseLadder hτ)

theorem locLen_relTowerID_eq_one {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    locLen (baseΩ τ) (relTowerID τ n) = 1 :=
  locLen_thetaSup_eq_one_of_ladder (baseLadder hτ) n

end RelativeTowerID

/-! ### 3. Exact relative-base `muBase τ` evaluation, sub-threshold bound, and `IsLeast` characterization -/

section RelativeMuBaseExact

/-- At level `0` over ANY base `τ ∈ E₁`, Wilken's `muBase τ (relTowerID τ 0) = ω`. -/
theorem muBase_relTowerID_zero {τ : O} (hτ : IsE1 τ) :
    muBase τ (relTowerID τ 0) = ω := by
  let L := baseLadder hτ
  have heps : IsEps (relTowerID τ 0) := isEps_relTowerID hτ 0
  have hM := baseLadder (.inr heps : IsE1 (relTowerID τ 0))
  have h0 : relTowerID τ 0 = thetaLim (baseΩ τ) 0 (nest (baseΩ τ) 1 1) :=
    thetaSup_eq_thetaLim_nest_of_ladder L 0
  have hnest11 : nest (baseΩ τ) 1 1 = baseΩ τ 1 := by
    rw [nest, if_neg (lt_irrefl _)]
    exact thetaLim_zero L 1
  have hA0 : arg0 (baseΩ τ) (relTowerID τ 0) = baseΩ τ 1 := by
    rw [h0, hnest11]
    exact arg0_thetaLim L (Omega_lt_thetaLimSup L 0)
  have hAD : argD (baseΩ τ) (relTowerID τ 0) = baseΩ τ 1 := by
    unfold argD
    rw [hA0]
    simpa only [add_zero] using
      ((lvl_split L (dvd_refl (baseΩ τ 1)) (L.pos 1)).1 :
        lvl (baseΩ τ) 0 (baseΩ τ 1 + 0) = baseΩ τ 1)
  have hhi : baseΩ (relTowerID τ 0) 0 < oneInf (baseΩ τ) := by
    simpa only [baseΩ_zero] using show relTowerID τ 0 < oneInf (baseΩ τ) from relTowerID_lt_infOp hτ 0
  have hiota0 : iotaT (baseΩ τ) (baseΩ (relTowerID τ 0)) 0 = 0 :=
    iotaT_eq L hM hhi (IT.zero hM)
  have hchi0 : chi (baseΩ (relTowerID τ 0)) 0 = 0 := chi_of_lt hM.zero_pos
  have hEq : argD (baseΩ τ) (relTowerID τ 0) = baseΩ τ 1 * ((0 : O) + ((1 : ℕ) : O)) := by
    rw [hAD, zero_add, Nat.cast_one, mul_one]
  unfold muBase
  rw [muOp_eq L (dvd_zero ω) hEq, hiota0, hchi0]
  simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_one, opow_one]

/-- For every epsilon number `α`, `muBase α (nextEps α) = ω`. -/
theorem muBase_nextEps_eq_omega {α : O} (hα : IsEps α) :
    muBase α (nextEps α) = ω := by
  rw [← relTowerID_zero_of_eps hα]
  exact muBase_relTowerID_zero (.inr hα)

/-- **General Relative-Base Tower Descent:** for EVERY `τ ∈ E₁` and EVERY `n : ℕ`,
`muBase τ (relTowerID τ (n + 1)) = relTowerID (relTowerID τ (n + 1)) n`. -/
theorem muBase_relTowerID_succ {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    muBase τ (relTowerID τ (n + 1)) = relTowerID (relTowerID τ (n + 1)) n := by
  let L := baseLadder hτ
  let a := relTowerID τ (n + 1)
  have heps : IsEps a := isEps_relTowerID hτ (n + 1)
  have hM := baseLadder (.inr heps : IsE1 a)
  have hE : a = nest (baseΩ τ) (n + 2) 0 := thetaSup_eq_nest L (Nat.succ_pos (n + 1))
  have hR := mu_nest_descends L hM (n + 2) (by omega) ((baseΩ_zero a).trans hE)
    (by simpa only [baseΩ_zero] using show a < oneInf (baseΩ τ) from relTowerID_lt_infOp hτ (n + 1))
  change muOp (baseΩ τ) (baseΩ a) a = thetaSup (baseΩ a) (n + 1) 0
  rw [thetaSup_eq_nest hM (Nat.succ_pos n)]
  simpa only [← hE, show n + 2 - 1 = n + 1 by omega] using hR

/-- At level `1` over ANY base `τ ∈ E₁`, `muBase τ (relTowerID τ 1) = nextEps (relTowerID τ 1)`. -/
theorem muBase_relTowerID_one {τ : O} (hτ : IsE1 τ) :
    muBase τ (relTowerID τ 1) = nextEps (relTowerID τ 1) := by
  rw [muBase_relTowerID_succ hτ 0]
  exact relTowerID_zero_of_eps (isEps_relTowerID hτ 1)

/-- At level `n + 2` over ANY base `τ ∈ E₁`, `muBase τ (relTowerID τ (n + 2))` strictly exceeds
`nextEps (relTowerID τ (n + 2))` and stays strictly below `alphaPlus (baseΩ τ) (relTowerID τ (n + 2))`. -/
theorem nextEps_lt_muBase_relTowerID_succ_succ {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    nextEps (relTowerID τ (n + 2)) < muBase τ (relTowerID τ (n + 2)) ∧
    muBase τ (relTowerID τ (n + 2)) < alphaPlus (baseΩ τ) (relTowerID τ (n + 2)) := by
  have heps : IsEps (relTowerID τ (n + 2)) := isEps_relTowerID hτ (n + 2)
  constructor
  · rw [← relTowerID_zero_of_eps heps, muBase_relTowerID_succ hτ (n + 1)]
    exact relTowerID_strictMono (.inr heps) (Nat.zero_lt_succ n)
  · exact (evalMuBounds hτ heps (lt_relTowerID hτ (n + 2)) (relTowerID_lt_infOp hτ (n + 2))).1

/-- Helper: `TRestr (baseΩ τ) α (limPart (argD (baseΩ τ) α / baseΩ τ 1))` for `τ ∈ E₁` and
epsilon `α ∈ (τ, infOp τ)`. -/
private theorem limPart_div_mem_TRestr_rel {τ α : O} (hτ : IsE1 τ) (hα : IsEps α)
    (hlo : τ < α) (hW : α < infOp τ) :
    TRestr (baseΩ τ) α (limPart (argD (baseΩ τ) α / baseΩ τ 1)) := by
  let L := baseLadder hτ
  have hT : IsTheta0 (baseΩ τ) α :=
    ⟨(TLim_zero_iff_lt_oneInf L (hW.trans (oneInf_lt L))).2 hW,
      principal_of_eps hα,
      by simpa only [baseΩ_zero] using hlo.le,
      hW.trans (oneInf_lt L)⟩
  have hM := baseLadder (.inr hα : IsE1 α)
  have hhi : baseΩ α 0 < oneInf (baseΩ τ) := by
    simpa only [baseΩ_zero] using show α < oneInf (baseΩ τ) from hW
  have hlo' : baseΩ τ 0 ≤ baseΩ α 0 := by simpa only [baseΩ_zero] using hlo.le
  obtain ⟨_, _, u⟩ := IT.total L hM hhi hlo' (argD_mem_TRestr L hT)
  have hα' : (ω : O) ^ baseΩ α 0 = baseΩ α 0 := by rw [baseΩ_zero]; exact hα
  obtain ⟨_, q, _, v, hq, _⟩ := IT.divideOmega L hM hhi hlo' hα' u (lvl_dvd 0 _)
  have hqeq : argD (baseΩ τ) α / baseΩ τ 1 = q := by
    simp only [baseΩ_zero] at hq
    rw [hq, Ordinal.mul_div_cancel _ (L.pos 1).ne']
  obtain ⟨k, hk⟩ := exists_lim_nat q
  have htr : TRestr (baseΩ τ) (baseΩ α 0) (limPart q + (k : ℕ)) := by
    rw [← hk]; exact v.tsub L hM hhi
  have hss : ∀ e, Summand e (limPart q) → Summand e (limPart q + (k : ℕ)) :=
    fun e he => summand_add_left he
      ((natCast_lt_omega0 k).trans_le (by
        simpa only [opow_one] using
          opow_le_opow_right (a := ω) omega0_pos (show 1 ≤ e + 1 from le_add_self)))
  have hres : TRestr (baseΩ τ) (baseΩ α 0) (limPart q) :=
    ⟨TLim_of_summands_subset L htr.1 hss,
      (starLim_le_of_summands L (TLim_mono L htr.1 1 (by decide)) hss).trans_lt htr.2⟩
  simpa only [baseΩ_zero, hqeq] using hres

/-- **Uniform Relative-Base Sub-Threshold Bound:** for every `τ ∈ E₁`, `n : ℕ`, and epsilon `α`
with `τ < α < relTowerID τ (n + 1)`, `muBase τ α < relTowerID α n`. -/
theorem muBase_lt_relTowerID_of_lt {τ : O} (hτ : IsE1 τ) (n : ℕ) {α : O}
    (hα : IsEps α) (hlo : τ < α) (hlt : α < relTowerID τ (n + 1)) :
    muBase τ α < relTowerID α n := by
  let L := baseLadder hτ
  have hW : α < infOp τ := hlt.trans (relTowerID_lt_infOp hτ (n + 1))
  have hM := baseLadder (.inr hα : IsE1 α)
  have hhi : baseΩ α 0 < oneInf (baseΩ τ) := by
    simpa only [baseΩ_zero] using show α < oneInf (baseΩ τ) from hW
  have hlo' : baseΩ τ 0 ≤ baseΩ α 0 := by simpa only [baseΩ_zero] using hlo.le
  have harg_lt : arg0 (baseΩ τ) α < nest (baseΩ τ) (n + 2) 1 :=
    arg0_lt_nest_of_lt_thetaSup_of_ladder L hα (by simpa only [baseΩ_zero] using hlo.le) hlt
  set q := argD (baseΩ τ) α / baseΩ τ 1
  have hargD_le : argD (baseΩ τ) α ≤ arg0 (baseΩ τ) α := by
    unfold argD
    exact le_self_add.trans_eq (lvl_add_mod0 (Ω := baseΩ τ) (arg0 (baseΩ τ) α))
  have hq_le : q ≤ argD (baseΩ τ) α := by
    have h1 : (1 : O) ≤ baseΩ τ 1 := Order.one_le_iff_pos.2 (L.pos 1)
    calc q = 1 * q := (one_mul q).symm
      _ ≤ baseΩ τ 1 * q := mul_le_mul_left h1 q
      _ ≤ baseΩ τ 1 * q + argD (baseΩ τ) α % baseΩ τ 1 := le_self_add
      _ = argD (baseΩ τ) α := Ordinal.div_add_mod (argD (baseΩ τ) α) (baseΩ τ 1)
  have hlim_le : limPart q ≤ q := by
    obtain ⟨k, hk⟩ := exists_lim_nat q
    exact le_self_add.trans_eq hk.symm
  have hlim_lt : limPart q < nest (baseΩ τ) (n + 2) 1 :=
    (hlim_le.trans (hq_le.trans hargD_le)).trans_lt harg_lt
  obtain ⟨s, hI⟩ := iota_nest_shift_rel L hM (n + 1) 0
  simp only [Nat.zero_add] at hI
  have hI_nest : IT (baseΩ τ) (baseΩ α) s (nest (baseΩ τ) (n + 2) 1) (nest (baseΩ α) (n + 1) 0) := by
    simpa only [show n + 1 + 1 = n + 2 by omega] using hI
  have htr_lim : TRestr (baseΩ τ) (baseΩ α 0) (limPart q) := by
    simpa only [baseΩ_zero] using limPart_div_mem_TRestr_rel hτ hα hlo hW
  have htr_nest : TRestr (baseΩ τ) (baseΩ α 0) (nest (baseΩ τ) (n + 2) 1) :=
    hI_nest.tsub L hM hhi
  have hx_lt : iotaT (baseΩ τ) (baseΩ α) (limPart q) < relTowerID α n := by
    unfold relTowerID
    rw [thetaSup_eq_nest hM (Nat.succ_pos n), ← iotaT_eq L hM hhi hI_nest]
    exact (iotaT_lt_iff L hM hhi hlo' htr_lim htr_nest).2 hlim_lt
  set E := relTowerID α n
  have hE_eps : IsEps E := isEps_relTowerID (.inr hα) n
  have hE_pos : (0 : O) < E := zero_lt_one.trans (one_lt_of_eps hE_eps)
  have hE_P : IsPrincipal (· + ·) E := principal_of_eps hE_eps
  have hE_lim : Order.IsSuccLimit E := by
    rw [← hE_eps]
    exact isSuccLimit_opow_left isSuccLimit_omega0 hE_pos.ne'
  have hω_le_E : (ω : O) ≤ E :=
    Ordinal.omega0_le_of_isSuccLimit hE_lim
  have hchi_lt : ((chi (baseΩ α) (iotaT (baseΩ τ) (baseΩ α) (limPart q)) : ℕ) : O) < E :=
    (natCast_lt_omega0 _).trans_le hω_le_E
  have hmod_lt : q % ω < E :=
    (Ordinal.mod_lt q omega0_pos.ne').trans_le hω_le_E
  have hexp_lt : iotaT (baseΩ τ) (baseΩ α) (limPart q) +
      ((chi (baseΩ α) (iotaT (baseΩ τ) (baseΩ α) (limPart q)) : ℕ) : O) + q % ω < E :=
    hE_P (hE_P hx_lt hchi_lt) hmod_lt
  unfold muBase muOp
  exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hexp_lt).trans_eq hE_eps

/-- Specialization to `n = 0`: for every `τ ∈ E₁` and epsilon `α ∈ (τ, relTowerID τ 1)`,
`muBase τ α < nextEps α`. -/
theorem muBase_lt_nextEps_of_lt_relTowerID_one {τ α : O} (hτ : IsE1 τ)
    (hα : IsEps α) (hlo : τ < α) (hlt : α < relTowerID τ 1) :
    muBase τ α < nextEps α := by
  rw [← relTowerID_zero_of_eps hα]
  exact muBase_lt_relTowerID_of_lt hτ 0 hα hlo hlt

/-- **Exact Relative-Base `IsLeast` Characterization of Wilken's Tower (All `τ ∈ E₁`, All `n : ℕ`):**
`relTowerID τ (n + 1)` is the **exact least** epsilon `α ∈ (τ, infOp τ)` with
`relTowerID α n ≤ muBase τ α`. -/
theorem relTowerID_succ_isLeast_muBase {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    IsLeast
      {α : O | τ < α ∧ α < infOp τ ∧ IsEps α ∧ relTowerID α n ≤ muBase τ α}
      (relTowerID τ (n + 1)) := by
  refine ⟨⟨lt_relTowerID hτ (n + 1), relTowerID_lt_infOp hτ (n + 1),
    isEps_relTowerID hτ (n + 1), (muBase_relTowerID_succ hτ n).ge⟩, ?_⟩
  rintro α ⟨hlo, _, hα, hge⟩
  by_contra hlt
  push Not at hlt
  exact (muBase_lt_relTowerID_of_lt hτ n hα hlo hlt).not_ge hge

/-- **Exact Wilken-Side Counterpart of `RelativeMuFirstLevel` (`n = 0`, All `τ ∈ E₁`):**
`relTowerID τ 1 = thetaSup (baseΩ τ) 2 0` is the **exact least** epsilon `α ∈ (τ, infOp τ)`
with `nextEps α ≤ muBase τ α`. -/
theorem relTowerID_one_isLeast_muBase_nextEps {τ : O} (hτ : IsE1 τ) :
    IsLeast
      {α : O | τ < α ∧ α < infOp τ ∧ IsEps α ∧ nextEps α ≤ muBase τ α}
      (relTowerID τ 1) := by
  refine ⟨⟨lt_relTowerID hτ 1, relTowerID_lt_infOp hτ 1,
    isEps_relTowerID hτ 1, (muBase_relTowerID_one hτ).ge⟩, ?_⟩
  rintro α ⟨hlo, _, hα, hge⟩
  by_contra hlt
  push Not at hlt
  exact (muBase_lt_nextEps_of_lt_relTowerID_one hτ hα hlo hlt).not_ge hge

end RelativeMuBaseExact

/-! ### 4. Exact `(n + 1)`-step iterated `muBase` descent chain -/

section IteratedMuBaseDescent

/-- Iterated `(base, value)` pair under Wilken's `muBase`: `(b, v) ↦ (v, muBase b v)`. -/
noncomputable def muDescentPair (τ α : O) : ℕ → O × O
  | 0     => (τ, α)
  | k + 1 => let p := muDescentPair τ α k; (p.2, muBase p.1 p.2)

/-- Base ordinal at step `k` of the iterated `muBase` descent from `(τ, α)`. -/
noncomputable def muDescentBase (τ α : O) (k : ℕ) : O := (muDescentPair τ α k).1

/-- Value ordinal at step `k` of the iterated `muBase` descent from `(τ, α)`. -/
noncomputable def muDescentVal (τ α : O) (k : ℕ) : O := (muDescentPair τ α k).2

@[simp] theorem muDescentBase_zero (τ α : O) : muDescentBase τ α 0 = τ := rfl
@[simp] theorem muDescentVal_zero (τ α : O) : muDescentVal τ α 0 = α := rfl

@[simp] theorem muDescentBase_succ (τ α : O) (k : ℕ) :
    muDescentBase τ α (k + 1) = muDescentVal τ α k := rfl

@[simp] theorem muDescentVal_succ (τ α : O) (k : ℕ) :
    muDescentVal τ α (k + 1) = muBase (muDescentBase τ α k) (muDescentVal τ α k) := rfl

/-- **Exact `k`-step descent invariant along `relTowerID τ n`:**
for every `τ ∈ E₁`, `n : ℕ`, and `k ≤ n`, step `k` has a valid base in `E₁` and value
`relTowerID (muDescentBase τ (relTowerID τ n) k) (n - k)`. -/
theorem muDescentPair_relTowerID {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    ∀ k ≤ n,
      IsE1 (muDescentBase τ (relTowerID τ n) k) ∧
      muDescentVal τ (relTowerID τ n) k =
        relTowerID (muDescentBase τ (relTowerID τ n) k) (n - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hτ, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨hb, hv⟩ := ih (Nat.le_of_succ_le hk)
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    have hval_k : muDescentVal τ (relTowerID τ n) k =
        relTowerID (muDescentBase τ (relTowerID τ n) k) ((n - (k + 1)) + 1) := by
      rw [hv, hnk]
    refine ⟨?_, ?_⟩
    · rw [muDescentBase_succ, hval_k]
      exact isE1_relTowerID hb _
    · rw [muDescentVal_succ, muDescentBase_succ, hval_k]
      exact muBase_relTowerID_succ hb (n - (k + 1))

/-- Along the descent from `(τ, relTowerID τ n)`, the base ordinals strictly increase
for all `k ≤ n`: `muDescentBase τ (relTowerID τ n) k < muDescentBase τ (relTowerID τ n) (k + 1)`. -/
theorem muDescentBase_strictStep_relTowerID {τ : O} (hτ : IsE1 τ) {n k : ℕ} (hk : k ≤ n) :
    muDescentBase τ (relTowerID τ n) k < muDescentBase τ (relTowerID τ n) (k + 1) := by
  obtain ⟨hb, hv⟩ := muDescentPair_relTowerID hτ n k hk
  rw [muDescentBase_succ, hv]
  exact lt_relTowerID hb (n - k)

/-- **Exact `(n + 1)`-step termination at `ω`:** starting from `(τ, relTowerID τ n)` for any
`τ ∈ E₁` and `n : ℕ`, the iterated `muBase` descent terminates at `ω` in `n + 1` steps. -/
theorem muDescentVal_relTowerID_terminates {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    muDescentVal τ (relTowerID τ n) (n + 1) = ω := by
  obtain ⟨hb, hv⟩ := muDescentPair_relTowerID hτ n n le_rfl
  rw [Nat.sub_self] at hv
  rw [muDescentVal_succ, hv]
  exact muBase_relTowerID_zero hb

/-- At step `n` of the descent from `(τ, relTowerID τ (n + 1))` (with `n + 1 ≥ 1`), the value is
`nextEps` of the step-`n` base (itself an epsilon number). -/
theorem muDescentVal_relTowerID_penultimate {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    muDescentVal τ (relTowerID τ (n + 1)) (n + 1) =
      nextEps (muDescentBase τ (relTowerID τ (n + 1)) (n + 1)) := by
  obtain ⟨_, hv⟩ := muDescentPair_relTowerID hτ (n + 1) (n + 1) le_rfl
  rw [Nat.sub_self] at hv
  have heps_base : IsEps (muDescentBase τ (relTowerID τ (n + 1)) (n + 1)) := by
    obtain ⟨hb_prev, hv_prev⟩ := muDescentPair_relTowerID hτ (n + 1) n (Nat.le_succ n)
    rw [muDescentBase_succ, hv_prev]
    exact isEps_relTowerID hb_prev _
  rw [hv, relTowerID_zero_of_eps heps_base]

end IteratedMuBaseDescent

/-! ### 5. Abstract relative-base `muBase τ` comparison bridge (conditional on matching `f` with `muBase τ`) -/

section AbstractRelativeBridge

/-- **Conditional relative-base `IsLeast` transfer (all `τ ∈ E₁`, all `n : ℕ`):**
for any ordinal function `f : O → O` (e.g. native `muVal` at `τ = 1` or Carlson's relative `μ^τ`),
if `f ≤ muBase τ` on epsilon numbers in `(τ, relTowerID τ (n + 1))` and
`muBase τ (relTowerID τ (n + 1)) ≤ f (relTowerID τ (n + 1))`, then `relTowerID τ (n + 1)` is the
exact least epsilon `α ∈ (τ, infOp τ)` with `relTowerID α n ≤ f α`. -/
theorem isLeast_relTowerID_succ_of_muBase_match {τ : O} (hτ : IsE1 τ) (n : ℕ) (f : O → O)
    (hlo : ∀ α, τ < α → α < relTowerID τ (n + 1) → IsEps α → f α ≤ muBase τ α)
    (hhi : muBase τ (relTowerID τ (n + 1)) ≤ f (relTowerID τ (n + 1))) :
    IsLeast
      {α : O | τ < α ∧ α < infOp τ ∧ IsEps α ∧ relTowerID α n ≤ f α}
      (relTowerID τ (n + 1)) := by
  refine ⟨⟨lt_relTowerID hτ (n + 1), relTowerID_lt_infOp hτ (n + 1),
    isEps_relTowerID hτ (n + 1), (muBase_relTowerID_succ hτ n).symm.le.trans hhi⟩, ?_⟩
  rintro α ⟨hα_lo, _, hα_eps, hα_ge⟩
  by_contra hlt
  push Not at hlt
  exact ((hlo α hα_lo hlt hα_eps).trans_lt
    (muBase_lt_relTowerID_of_lt hτ n hα_eps hα_lo hlt)).not_ge hα_ge

/-- Specialization to `n = 0`: pairs directly with `RelativeMuFirstLevel` once `f = μ^τ` is matched
with `muBase τ` at and below `relTowerID τ 1`. -/
theorem isLeast_relTowerID_one_of_muBase_match {τ : O} (hτ : IsE1 τ) (f : O → O)
    (hlo : ∀ α, τ < α → α < relTowerID τ 1 → IsEps α → f α ≤ muBase τ α)
    (hhi : muBase τ (relTowerID τ 1) ≤ f (relTowerID τ 1)) :
    IsLeast
      {α : O | τ < α ∧ α < infOp τ ∧ IsEps α ∧ nextEps α ≤ f α}
      (relTowerID τ 1) := by
  refine ⟨⟨lt_relTowerID hτ 1, relTowerID_lt_infOp hτ 1,
    isEps_relTowerID hτ 1, (muBase_relTowerID_one hτ).symm.le.trans hhi⟩, ?_⟩
  rintro α ⟨hα_lo, _, hα_eps, hα_ge⟩
  by_contra hlt
  push Not at hlt
  exact ((hlo α hα_lo hlt hα_eps).trans_lt
    (muBase_lt_nextEps_of_lt_relTowerID_one hτ hα_eps hα_lo hlt)).not_ge hα_ge

end AbstractRelativeBridge

/-! ### 6. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmegaMul4 : NONote := ⟨.oadd nOne.val 4 .zero, by decide⟩
private def nPowOmegaMul4 : NONote := ⟨.oadd nOmegaMul4.val 1 .zero, by decide⟩
private def nPowOmegaMul4End : NONote :=
  ⟨.oadd nOmegaMul4.val 1 (.oadd nOne.val 4 nOne.val), by decide⟩
private def nOmegaCube : NONote := ⟨.oadd nThree.val 1 .zero, by decide⟩
private def nPowOmegaCube : NONote := ⟨.oadd nOmegaCube.val 1 .zero, by decide⟩
private def nPowOmegaCubeEnd : NONote :=
  ⟨.oadd nOmegaCube.val 1 (.oadd nThree.val 1 nThree.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω · 4)) = ω ^ (ω · 4) + ω · 4 + 1`. -/
theorem r1calc_endpoint_pow_omega_mul4 :
    endpoint nPowOmegaMul4.val = nPowOmegaMul4End.val := by decide

theorem r1calc_interval_pow_omega_mul4 :
    intervalCheck nPowOmegaMul4 nPowOmegaMul4End = true := by decide

/-- Below `ε₀`: `endpoint (ω ^ (ω ^ 3)) = ω ^ (ω ^ 3) + ω ^ 3 + 3`. -/
theorem r1calc_endpoint_pow_omegaCube :
    endpoint nPowOmegaCube.val = nPowOmegaCubeEnd.val := by decide

theorem r1calc_interval_pow_omegaCube :
    intervalCheck nPowOmegaCube nPowOmegaCubeEnd = true := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower

#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.isEps_oneInf_of_ladder
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.locLen_thetaSup_eq_one_of_ladder
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.arg0_lt_nest_of_lt_thetaSup_of_ladder
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.relTowerID_one_eq_towerID
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.relTowerID_zero_of_eps
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.relTowerID_strictMono
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.iSup_relTowerID_eq_infOp
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.isEps_infOp
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.muBase_relTowerID_zero
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.muBase_nextEps_eq_omega
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.muBase_relTowerID_succ
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.muBase_relTowerID_one
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.nextEps_lt_muBase_relTowerID_succ_succ
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.muBase_lt_relTowerID_of_lt
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.muBase_lt_nextEps_of_lt_relTowerID_one
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.relTowerID_succ_isLeast_muBase
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.relTowerID_one_isLeast_muBase_nextEps
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.muDescentPair_relTowerID
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.muDescentBase_strictStep_relTowerID
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.muDescentVal_relTowerID_terminates
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.muDescentVal_relTowerID_penultimate
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.isLeast_relTowerID_succ_of_muBase_match
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.isLeast_relTowerID_one_of_muBase_match
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.r1calc_endpoint_pow_omega_mul4
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.r1calc_interval_pow_omega_mul4
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.r1calc_endpoint_pow_omegaCube
#print axioms LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower.r1calc_interval_pow_omegaCube
