import LogicUnity.CrossRepo.HeightWitnessSplit
import LogicUnity.CrossRepo.DotCompilerNextWall
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import LogicUnity.CrossRepo.RnAnswerCoreReduction
import R1Calculator

/-!
# HEIGHT: Uniform-in-Level Chain Supremum, Wilken Tower Split, and Level-Unbounded Open-Wall Reach

Advances `ROADMAP.md` active target **HEIGHT** (`coreBound = Wilken2021.oneInf stdΩ`):

1. **Unconditional pure-`R₂` chain supremum for `coreBound` (uniform in `d : ℕ`):**
   - `chainCode_hasZeroEdge`: every `(d + 2)`-point `<₂`-chain code `chainCode (d + 2)` has a
     zero-edge (`HasZeroEdge`), providing an unconditional uniform family of positive seeds across
     all chain lengths.
   - `coreBound_eq_iSup_chainValue`: unconditionally in pure `R₂`,
     `coreBound = ⨆ d : ℕ, chainValue (d + 2)`.
   - `coreBound_le_iff_chainValue_le`: `coreBound ≤ L ↔ ∀ d : ℕ, chainValue (d + 2) ≤ L`.
   - `coreBound_le_oneInf_iff_chainValue_lt`:
     `coreBound ≤ oneInf stdΩ ↔ ∀ d : ℕ, ∃ m : ℕ, chainValue (d + 2) < thetaSup stdΩ (m + 1) 0`.

2. **Uniform-in-`n` structure of Wilken's tower `bigTheta` / `thetaSup` / `oneInf` and HEIGHT split:**
   - `bigTheta_lt_succ_k`, `bigTheta_strictMono_k`, `bigTheta_lt_thetaSup`, `thetaSup_isSuccLimit`:
     for every `n > 0` and `j < n`, `k ↦ bigTheta Ω n k j` is strictly increasing and its supremum
     `thetaSup Ω n j` is a limit ordinal (from `Ladder Ω` only).
   - `oneInf_le_coreBound_of_uniform_stops`, `oneInf_le_coreBound_of_uniform_min1`,
     `oneInf_le_coreBound_of_uniform_openWall`: uniform-in-`n` `Stops` / cofinal `Min1` / cofinal
     `OpenWall` below `thetaSup stdΩ (n + 1) 0` imply `oneInf stdΩ ≤ coreBound`.
   - `coreBound_eq_oneInf_of_uniform_split`: combines the uniform chain upper bound with uniform
     cofinal `≤₁`-minimal points below each `thetaSup stdΩ (n + 1) 0` to yield
     `coreBound = oneInf stdΩ`.

3. **Level-unbounded open walls, `Stops`, and full row-1 reach in pure `R₂` (generalizing A-R1485):**
   - For ANY positive pure-`R₂` seed `c` (`hc : pattern 2 c`, `hz : HasZeroEdge c`) with
     `canonicalValue 2 c < E := nfp (ω^·) (valueIndex (asValue c hc))`:
     - `openWall_nfp_of_positive_seed`: `OpenWall rows E` (hence `Min1 (rows 1) E` and
       `E ≤ coreBound`),
     - `stops_nfp_of_positive_seed`: `RoadmapHeight.Stops rows E`, witnessed by the strictly
       monotone cofinal open-wall family `seedWall c η := ω ^ (canonicalValue 2 c + 1 + η)`,
     - `seedWall_reaches`, `nfp_reaches_of_positive_seed`: full row-1 reach
       `∀ d < E, rows 1 E (E + d)`.
   - **Successor-seed upgrade (`openWall_nextEps_of_positive_seed`, `nextEps_reaches_of_positive_seed`):**
     For ANY positive seed `c` with `α := valueIndex (asValue c hc)` and
     `E' := nfp (ω^·) (α + 1)` (strictly above `α`, even when `α` is already an epsilon number),
     the local wall bound `lhVal α < E'` implies `OpenWall rows E'`, `Stops rows E'`,
     `E' ≤ coreBound`, and `∀ d < E', rows 1 E' (E' + d)`, with no bound on the level.
   - **Chain-seed instantiation (`chain_nextEps_openWall_and_reach`):** applies the successor-seed
     upgrade to `chainCode (d + 2)` at every `d : ℕ`.

4. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightUniformLevels

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff stops_upper internal_test)
open LogicUnity.CrossRepo.HeightWitnessSplit (min1_of_openWall stops_of_cofinal_min1
  stops_of_cofinal_openWall le_coreBound_of_cofinal_min1)
open LogicUnity.CrossRepo.RnCanonicalValueLimit LogicUnity.CrossRepo.RnKappaIndex
  LogicUnity.CrossRepo.RnKappaRecursion LogicUnity.CrossRepo.RnGeneralCoreHierarchy
  LogicUnity.CrossRepo.RnGeneralKappaRecursion LogicUnity.CrossRepo.RnSerialCalibration
  LogicUnity.CrossRepo.RnTopPointUnconditional LogicUnity.CrossRepo.RnRootsEps
  LogicUnity.CrossRepo.RnChainVeblenCube LogicUnity.CrossRepo.RnSmallVeblenOrdinal
  LogicUnity.CrossRepo.FiniteArityVeblen LogicUnity.CrossRepo.DotCompilerSerialAll
  LogicUnity.CrossRepo.DotCompilerOmegaPower LogicUnity.CrossRepo.UnitNotationCompilerPowOmega
  LogicUnity.CrossRepo.DotCompilerNextWall
open LogicUnity.CrossRepo.Wilken2021
open scoped Ordinal

abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR : presents (· ≤ 2) false rows := RnWilken313.presents_rows

/-! ### 1. Unconditional pure-`R₂` chain supremum for `coreBound` -/

section ChainSupremum

/-- Every `(d + 2)`-point `<₂`-chain code `chainCode (d + 2)` has a row-1 edge from `0` to `1`. -/
theorem chainCode_hasZeroEdge (d : ℕ) : HasZeroEdge (chainCode (d + 2)) := by
  refine ⟨1, by decide, by rw [chainCode_size]; omega, ?_⟩
  exact (chainCode_first (N := d + 2) (i := 0) (j := 1) (by omega) (by omega)).2 (by omega)

/-- **Unconditional chain supremum theorem:** in pure `R₂`, `coreBound` is exactly the supremum
of the canonical `<₂`-chain values `chainValue (d + 2)`. -/
theorem coreBound_eq_iSup_chainValue :
    coreBound = ⨆ d : ℕ, chainValue (d + 2) := by
  apply le_antisymm
  · rw [← rich_iff hR]
    intro n hn
    obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, -⟩ :=
      chainValue_spec hR (N := n + 1) (by omega)
    have hsz : size (chainCode (n + 1)) = n + 1 := chainCode_size (n + 1)
    let g : Fin n → O := fun i => f ⟨i.val, by omega⟩
    have hg_mono : StrictMono g := fun i j hij => hf_mono (Fin.mk_lt_mk.2 hij)
    have htop : f ⟨n, by omega⟩ ≤ ⨆ d : ℕ, chainValue (d + 2) := by
      have hle : f ⟨n, by omega⟩ ≤ chainValue (n + 1) := hf_max ⟨⟨n, by omega⟩, rfl⟩
      have hcv : chainValue (n + 1) = chainValue ((n - 1) + 2) := congrArg chainValue (by omega)
      exact hle.trans (hcv.le.trans (Ordinal.le_iSup (fun d : ℕ => chainValue (d + 2)) (n - 1)))
    refine ⟨g, hg_mono, fun i => ?_, fun i j hij => ?_⟩
    · exact (hf_mono (Fin.mk_lt_mk.2 i.isLt)).trans_le htop
    · exact hf_rel 2 (by decide) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        ((chainCode_second (N := n + 1) (by omega) (by omega)).2 hij)
  · refine Ordinal.iSup_le fun d => ?_
    exact (canonical_lt_coreBound (chainCanon (N := d + 2) (by omega))).le

/-- `coreBound ≤ L` iff every `(d + 2)`-point `<₂`-chain canonical value is at most `L`. -/
theorem coreBound_le_iff_chainValue_le (L : O) :
    coreBound ≤ L ↔ ∀ d : ℕ, chainValue (d + 2) ≤ L := by
  rw [coreBound_eq_iSup_chainValue]
  exact ⟨fun h d => (Ordinal.le_iSup (fun d : ℕ => chainValue (d + 2)) d).trans h,
    Ordinal.iSup_le⟩

/-- **Uniform-in-level `Rich` reduction for `C ≤ W`:** `coreBound ≤ oneInf stdΩ` iff every
`(d + 2)`-point `<₂`-chain value `chainValue (d + 2)` lies strictly below some finite Wilken
tower level `thetaSup stdΩ (m + 1) 0`. -/
theorem coreBound_le_oneInf_iff_chainValue_lt :
    coreBound ≤ oneInf stdΩ ↔
      ∀ d : ℕ, ∃ m : ℕ, chainValue (d + 2) < thetaSup stdΩ (m + 1) 0 := by
  constructor
  · intro h d
    have hlt : chainValue (d + 2) < oneInf stdΩ :=
      (canonical_lt_coreBound (chainCanon (N := d + 2) (by omega))).trans_le h
    unfold oneInf at hlt
    exact Ordinal.lt_iSup_iff.1 hlt
  · intro h
    rw [coreBound_le_iff_chainValue_le]
    intro d
    obtain ⟨m, hm⟩ := h d
    exact hm.le.trans (Ordinal.le_iSup (fun k : ℕ => thetaSup stdΩ (k + 1) 0) m)

end ChainSupremum

/-! ### 2. Uniform-in-`n` structure of Wilken's tower and HEIGHT split criteria -/

section WilkenUniformTower

variable {Ω : ℕ → O} (L : Ladder Ω)
include L

/-- For every `n > 0`, `j < n`, and `k : ℕ`, `Θⁿⱼ(k) < Θⁿⱼ(k + 1)`. -/
theorem bigTheta_lt_succ_k {n j : ℕ} (hj : j < n) (k : ℕ) :
    bigTheta Ω n k j < bigTheta Ω n (k + 1) j := by
  suffices H : ∀ d j, j + 1 + d = n → bigTheta Ω n k j < bigTheta Ω n (k + 1) j by
    exact H (n - (j + 1)) j (by omega)
  intro d
  induction d with
  | zero =>
    intro j hjd
    have hlt : bigTheta Ω n k j < Ω (j + 1) := (bigTheta_collapse L (by omega) k).1
    rw [bigTheta_top (by omega)] at hlt
    rw [bigTheta_top (by omega), bigTheta_top (by omega), Function.iterate_succ_apply']
    exact lt_theta (by omega) L hlt
  | succ d ih =>
    intro j hjd
    have hlt_jn : j + 1 < n := by omega
    have hprev : bigTheta Ω n k (j + 1) < bigTheta Ω n (k + 1) (j + 1) := ih (j + 1) (by omega)
    have hcol_k := bigTheta_collapse L (by omega : j + 1 < n) k
    have hcol_succ := bigTheta_collapse L (by omega : j < n) (k + 1)
    rw [bigTheta_of_lt hlt_jn, bigTheta_of_lt hlt_jn]
    rw [bigTheta_of_lt hlt_jn] at hcol_succ
    exact theta_lt_theta (by omega) hprev hcol_succ.1
      (hcol_k.2 j (Nat.lt_succ_self j) _ _)
      (by
        have hcol_jk := (bigTheta_collapse L (by omega : j < n) k).1
        rwa [bigTheta_of_lt hlt_jn] at hcol_jk)

/-- For every `n > 0` and `j < n`, `k ↦ Θⁿⱼ(k)` is strictly increasing. -/
theorem bigTheta_strictMono_k {n j : ℕ} (hj : j < n) :
    StrictMono (fun k => bigTheta Ω n k j) :=
  strictMono_nat_of_lt_succ (bigTheta_lt_succ_k L hj)

/-- For every `n > 0`, `j < n`, and `k : ℕ`, `Θⁿⱼ(k) < θⁿⱼ`. -/
theorem bigTheta_lt_thetaSup {n j : ℕ} (hj : j < n) (k : ℕ) :
    bigTheta Ω n k j < thetaSup Ω n j :=
  (bigTheta_lt_succ_k L hj k).trans_le (Ordinal.le_iSup (fun i => bigTheta Ω n i j) (k + 1))

/-- For every `n > 0` and `j < n`, `θⁿⱼ` is a limit ordinal. -/
theorem thetaSup_isSuccLimit {n j : ℕ} (hj : j < n) :
    IsSuccLimit (thetaSup Ω n j) := by
  have hpos : 0 < thetaSup Ω n j :=
    (zero_le (a := bigTheta Ω n 0 j)).trans_lt (bigTheta_lt_thetaSup L hj 0)
  refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', fun a ha => ?_⟩
  have hlt : a < ⨆ k, bigTheta Ω n k j := ha.lt
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hlt
  exact ha.2 hk (bigTheta_lt_thetaSup L hj k)

end WilkenUniformTower

section HeightUniformSplit

variable {R : Rows}

/-- Uniform-in-`n` `Stops` at every Wilken level `thetaSup stdΩ (n + 1) 0` implies
`oneInf stdΩ ≤ coreBound`. -/
theorem oneInf_le_coreBound_of_uniform_stops (hR : presents (· ≤ 2) false R)
    (h : ∀ n : ℕ, Stops R (thetaSup stdΩ (n + 1) 0)) :
    oneInf stdΩ ≤ coreBound :=
  Ordinal.iSup_le fun n => stops_upper hR (thetaSup stdΩ (n + 1) 0) (h n)

/-- Uniform-in-`n` cofinal `≤₁`-minimal points below every Wilken level `thetaSup stdΩ (n + 1) 0`
imply `oneInf stdΩ ≤ coreBound`. -/
theorem oneInf_le_coreBound_of_uniform_min1 (hR : presents (· ≤ 2) false R)
    (h : ∀ n : ℕ, ∀ x < thetaSup stdΩ (n + 1) 0,
      ∃ κ, x < κ ∧ κ < thetaSup stdΩ (n + 1) 0 ∧ Min1 (R 1) κ) :
    oneInf stdΩ ≤ coreBound :=
  oneInf_le_coreBound_of_uniform_stops hR fun n => stops_of_cofinal_min1 (h n)

/-- Uniform-in-`n` cofinal open walls below every Wilken level `thetaSup stdΩ (n + 1) 0`
imply `oneInf stdΩ ≤ coreBound`. -/
theorem oneInf_le_coreBound_of_uniform_openWall (hR : presents (· ≤ 2) false R)
    (h : ∀ n : ℕ, ∀ x < thetaSup stdΩ (n + 1) 0,
      ∃ X, x < X ∧ X < thetaSup stdΩ (n + 1) 0 ∧ OpenWall R X) :
    oneInf stdΩ ≤ coreBound :=
  oneInf_le_coreBound_of_uniform_stops hR fun n => stops_of_cofinal_openWall (h n)

/-- **Uniform-in-level `C = W` criterion (`coreBound = oneInf stdΩ`):**
combining (1) a finite Wilken level bound on every `<₂`-chain value `chainValue (d + 2)` with
(2) uniform-in-`n` cofinal `≤₁`-minimal points below each `thetaSup stdΩ (n + 1) 0` settles
`coreBound = oneInf stdΩ`. -/
theorem coreBound_eq_oneInf_of_uniform_split
    (hRich : ∀ d : ℕ, ∃ m : ℕ, chainValue (d + 2) < thetaSup stdΩ (m + 1) 0)
    (hStops : ∀ n : ℕ, ∀ x < thetaSup stdΩ (n + 1) 0,
      ∃ κ, x < κ ∧ κ < thetaSup stdΩ (n + 1) 0 ∧ Min1 (rows 1) κ) :
    coreBound = oneInf stdΩ :=
  le_antisymm
    (coreBound_le_oneInf_iff_chainValue_lt.2 hRich)
    (oneInf_le_coreBound_of_uniform_min1 hR hStops)

end HeightUniformSplit

/-! ### 3. Level-unbounded open walls, `Stops`, and full row-1 reach (generalizing A-R1485) -/

section LevelUnboundedOpenWalls

/-- `nfp (ω ^ ·) a` is a fixed point of `ω ^ ·` (an epsilon number). -/
theorem omega0_opow_nfp_opow (a : O) :
    (ω : O) ^ nfp (fun x : O => ω ^ x) a = nfp (fun x : O => ω ^ x) a :=
  nfp_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0) a

/-- `nfp (ω ^ ·) a` is additively principal. -/
theorem nfp_opow_principal (a : O) : IsPrincipal (· + ·) (nfp (fun x : O => ω ^ x) a) := by
  rw [← omega0_opow_nfp_opow a]
  exact isPrincipal_add_omega0_opow _

/-- `1 < nfp (ω ^ ·) a` for every ordinal `a`. -/
theorem one_lt_nfp_opow (a : O) : (1 : O) < nfp (fun x : O => ω ^ x) a := by
  have h0 : (0 : O) < nfp (fun x : O => ω ^ x) a := by
    calc (0 : O) < (ω : O) ^ a := Ordinal.opow_pos a Ordinal.omega0_pos
      _ ≤ (ω : O) ^ nfp (fun x : O => ω ^ x) a :=
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (le_nfp _ a)
      _ = nfp (fun x : O => ω ^ x) a := omega0_opow_nfp_opow a
  rw [← omega0_opow_nfp_opow a]
  calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero ω).symm
    _ < (ω : O) ^ nfp (fun x : O => ω ^ x) a :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h0

/-- The open-wall family `seedWall c η := ω ^ (canonicalValue 2 c + 1 + η)` above any seed `c`. -/
noncomputable def seedWall (c : ℕ) (η : O) : O :=
  (ω : O) ^ (canonicalValue 2 c + 1 + η)

theorem seedWall_principal (c : ℕ) (η : O) : IsPrincipal (· + ·) (seedWall c η) :=
  isPrincipal_add_omega0_opow _

theorem seedWall_strictMono (c : ℕ) : StrictMono (seedWall c) := fun _ _ h =>
  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 ((add_lt_add_iff_left _).2 h)

theorem canonicalValue_lt_seedWall (c : ℕ) (η : O) :
    canonicalValue 2 c < seedWall c η :=
  (lt_add_one _).trans_le (le_self_add.trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0))

theorem one_lt_seedWall (c : ℕ) (η : O) : (1 : O) < seedWall c η := by
  have hpos : (0 : O) < canonicalValue 2 c + 1 + η :=
    ((zero_le (a := canonicalValue 2 c)).trans_lt (lt_add_one _)).trans_le le_self_add
  calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero ω).symm
    _ < (ω : O) ^ (canonicalValue 2 c + 1 + η) :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hpos

theorem le_seedWall (c : ℕ) (η : O) : η ≤ seedWall c η :=
  le_add_self.trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)

theorem seedWall_lt_nfp {c : ℕ} {E η : O}
    (hE_fix : (ω : O) ^ E = E) (hE_ap : IsPrincipal (· + ·) E) (h1 : (1 : O) < E)
    (ht : canonicalValue 2 c < E) (hη : η < E) :
    seedWall c η < E := by
  have hbase : canonicalValue 2 c + 1 < E := hE_ap ht h1
  have hsum : canonicalValue 2 c + 1 + η < E := hE_ap hbase hη
  have hpow := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hsum
  rwa [hE_fix] at hpow

/-- **Level-unbounded open wall at `E = nfp (ω^·) (valueIndex c)`** for any positive seed `c`
with `canonicalValue 2 c < E`. -/
theorem openWall_nfp_of_positive_seed {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c)
    (ht : canonicalValue 2 c < nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))) :
    OpenWall rows (nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))) :=
  openWall_of_positive_seed hc hz (nfp_opow_principal _) ht le_rfl

/-- `Min1 (rows 1)` at `E = nfp (ω^·) (valueIndex c)` for any positive seed `c`. -/
theorem min1_nfp_of_positive_seed {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c)
    (ht : canonicalValue 2 c < nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))) :
    Min1 (rows 1) (nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))) :=
  min1_of_openWall (openWall_nfp_of_positive_seed hc hz ht)

/-- Every `seedWall c η` (`η < E`) is an open wall in pure `R₂`. -/
theorem seedWall_open_of_positive_seed {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c)
    (ht : canonicalValue 2 c < nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc)))
    {η : O} (hη : η < nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))) :
    OpenWall rows (seedWall c η) :=
  openWall_of_positive_seed hc hz (seedWall_principal c η)
    (canonicalValue_lt_seedWall c η)
    (seedWall_lt_nfp (omega0_opow_nfp_opow _) (nfp_opow_principal _) (one_lt_nfp_opow _) ht hη).le

/-- **Level-unbounded `Stops`:** for any positive seed `c` with `canonicalValue 2 c < E`,
`E = nfp (ω^·) (valueIndex c)` satisfies `RoadmapHeight.Stops rows E` via the cofinal open-wall
family `seedWall c η`. -/
theorem stops_nfp_of_positive_seed {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c)
    (ht : canonicalValue 2 c < nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))) :
    Stops rows (nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))) := by
  let E := nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))
  apply stops_of_cofinal_openWall
  intro x hx
  have hlt : x + 1 < E := nfp_opow_principal _ hx (one_lt_nfp_opow _)
  refine ⟨seedWall c (x + 1), (lt_add_one x).trans_le (le_seedWall c (x + 1)),
    seedWall_lt_nfp (omega0_opow_nfp_opow _) (nfp_opow_principal _) (one_lt_nfp_opow _) ht hlt,
    seedWall_open_of_positive_seed hc hz ht hlt⟩

/-- **Level-unbounded lower bound on `coreBound`:** `nfp (ω^·) (valueIndex c) ≤ coreBound`
for any positive seed `c` with `canonicalValue 2 c < nfp (ω^·) (valueIndex c)`. -/
theorem nfp_le_coreBound_of_positive_seed {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c)
    (ht : canonicalValue 2 c < nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))) :
    nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc)) ≤ coreBound :=
  stops_upper hR _ (stops_nfp_of_positive_seed hc hz ht)

/-- **Uniform row-1 reach along `seedWall c η`:** for every `η < E` and `d ≤ η`,
`rows 1 (seedWall c η) (seedWall c η + d)`. -/
theorem seedWall_reaches_of_positive_seed {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c)
    (ht : canonicalValue 2 c < nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))) :
    ∀ η < nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc)),
      ∀ d ≤ η, rows 1 (seedWall c η) (seedWall c η + d) := by
  let E := nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη
    have step : ∀ d < η, rows 1 (seedWall c η) (seedWall c η + (d + 1)) := by
      intro d hd
      have hdE : d < E := hd.trans hη
      exact (reach_step hR
        (seedWall_open_of_positive_seed hc hz ht hη)
        (seedWall_principal c η) (one_lt_seedWall c η)
        (seedWall_open_of_positive_seed hc hz ht hdE)
        ((zero_lt_one : (0 : O) < 1).trans (one_lt_seedWall c d))
        (not_succ_of_principal (seedWall_principal c d) (one_lt_seedWall c d))
        (seedWall_strictMono c hd)
        (hd.trans_le (le_seedWall c η))
        (ih d hd hdE)).2
    have lower : ∀ d < η, rows 1 (seedWall c η) (seedWall c η + d) := fun d hd =>
      RnUpperWitness.rows1_between' hR le_self_add
        ((add_le_add_iff_left _).2 le_self_add) (step d hd)
    intro d hd
    rcases hd.lt_or_eq with h | rfl
    · exact lower d h
    rcases eq_zero_or_pos d with rfl | hd0
    · simpa only [add_zero] using rows_refl hR one_pos (by decide) (seedWall c (0 : O))
    by_cases hsucc : ∃ d', d' + 1 = d
    · obtain ⟨d', hd'⟩ := hsucc
      exact hd' ▸ step d' (hd' ▸ lt_add_one d')
    · exact RnUpperWitness.reach_closed_block hR
        (fun o ho => (Order.add_one_le_of_lt ho).lt_of_ne (fun e => hsucc ⟨o, e⟩)) hd0 lower

/-- **Level-unbounded full row-1 reach at `E = nfp (ω^·) (valueIndex c)`:**
for every `d < E`, `rows 1 E (E + d)` (generalizing `DotCompilerNextWall.bandEnd_reaches`
from `ε_{ω^ω + 1}` to arbitrary positive seeds with no bound on the level). -/
theorem nfp_reaches_of_positive_seed {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c)
    (ht : canonicalValue 2 c < nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc)))
    (d : O) (hd : d < nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc))) :
    rows 1 (nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc)))
      (nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc)) + d) := by
  have h := (reach_step hR
    (openWall_nfp_of_positive_seed hc hz ht)
    (nfp_opow_principal _) (one_lt_nfp_opow _)
    (seedWall_open_of_positive_seed hc hz ht hd)
    ((zero_lt_one : (0 : O) < 1).trans (one_lt_seedWall c d))
    (not_succ_of_principal (seedWall_principal c d) (one_lt_seedWall c d))
    (seedWall_lt_nfp (omega0_opow_nfp_opow _) (nfp_opow_principal _) (one_lt_nfp_opow _) ht hd)
    hd (seedWall_reaches_of_positive_seed hc hz ht d hd)).2
  exact RnUpperWitness.rows1_between' hR le_self_add
    ((add_le_add_iff_left _).2 le_self_add) h

/-! #### Successor-seed upgrade (`nfp (ω^·) (α + 1)`) and chain-seed instantiation -/

/-- `addIsolatedTop 2 c` preserves `HasZeroEdge`. -/
theorem addIsolatedTop_hasZeroEdge {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c) :
    HasZeroEdge (addIsolatedTop 2 c) := by
  obtain ⟨j, hjp, hjs, he⟩ := hz
  refine ⟨j, hjp, by rw [addIsolatedTop_size]; omega, ?_⟩
  exact (addIsolatedTop_rel_lt (by decide) (by decide) hc.1 hjs).2 he

/-- `addIsolatedTop 2 c` increments `valueIndex` by `1`. -/
theorem addIsolatedTop_valueIndex {c : ℕ} (hc : pattern 2 c) :
    valueIndex (asValue (addIsolatedTop 2 c) (addIsolatedTop_pattern hc)) =
      valueIndex (asValue c hc) + 1 := by
  have hlt := valueIndex_lt_answer (asValue c hc)
  have h1 := canonicalAnswer_add_one_lt hlt
  have heq : asValue (addIsolatedTop 2 c) (addIsolatedTop_pattern hc) =
      ⟨lhVal (valueIndex (asValue c hc) + 1), lhVal_mem h1⟩ := by
    apply Subtype.ext
    change canonicalValue 2 (addIsolatedTop 2 c) = lhVal (valueIndex (asValue c hc) + 1)
    calc canonicalValue 2 (addIsolatedTop 2 c)
        = canonicalValue 2 c + 1 := canonicalValue_addIsolatedTop_eq hc
      _ = lhVal (valueIndex (asValue c hc)) + 1 := by rw [lhVal_valueIndex]; rfl
      _ = lhVal (valueIndex (asValue c hc) + 1) := by
          simpa only [lhValN_two_eq] using (lhValN_succ hlt).symm
  rw [heq, valueIndex_lhVal h1]

/-- **Successor-seed open-wall, `Stops`, `≤ coreBound`, and full row-1 reach theorem:**
for ANY positive seed `c` (`hc : pattern 2 c`, `hz : HasZeroEdge c`) with `α := valueIndex c`
and `E' := nfp (ω^·) (α + 1)` (the least epsilon number strictly above `α`), the local wall
bound `canonicalValue 2 c < E'` implies `α < E'`, `OpenWall rows E'`, `Stops rows E'`,
`E' ≤ coreBound`, and `∀ d < E', rows 1 E' (E' + d)`. -/
theorem nextEps_of_positive_seed {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c)
    (ht : canonicalValue 2 c <
      nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc) + 1)) :
    let E' := nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc) + 1)
    valueIndex (asValue c hc) < E' ∧
      OpenWall rows E' ∧
      Stops rows E' ∧
      E' ≤ coreBound ∧
      ∀ d < E', rows 1 E' (E' + d) := by
  let c' := addIsolatedTop 2 c
  have hc' : pattern 2 c' := addIsolatedTop_pattern hc
  have hz' : HasZeroEdge c' := addIsolatedTop_hasZeroEdge hc hz
  have hidx : valueIndex (asValue c' hc') = valueIndex (asValue c hc) + 1 :=
    addIsolatedTop_valueIndex hc
  have ht' : canonicalValue 2 c' < nfp (fun x : O => ω ^ x) (valueIndex (asValue c' hc')) := by
    rw [hidx]
    change canonicalValue 2 (addIsolatedTop 2 c) < _
    rw [canonicalValue_addIsolatedTop_eq hc]
    exact nfp_opow_principal _ ht (one_lt_nfp_opow _)
  have hα_lt : valueIndex (asValue c hc) <
      nfp (fun x : O => ω ^ x) (valueIndex (asValue c hc) + 1) :=
    (lt_add_one _).trans_le (le_nfp (fun x : O => ω ^ x) _)
  refine ⟨hα_lt, ?_, ?_, ?_, ?_⟩
  · simpa only [hidx] using openWall_nfp_of_positive_seed hc' hz' ht'
  · simpa only [hidx] using stops_nfp_of_positive_seed hc' hz' ht'
  · simpa only [hidx] using nfp_le_coreBound_of_positive_seed hc' hz' ht'
  · intro d hd
    simpa only [hidx] using nfp_reaches_of_positive_seed hc' hz' ht' d (by rwa [hidx])

/-- **Uniform chain-seed instantiation:** for EVERY `d : ℕ`, if the `(d + 2)`-point `<₂`-chain
value `chainValue (d + 2)` lies below the next epsilon number
`E'_d := nfp (ω^·) (valueIndex (chainCanon (d + 2)) + 1)`, then `svoStep d < E'_d` and `E'_d`
is an open wall with `Stops`, `E'_d ≤ coreBound`, and full row-1 reach up to `E'_d`. -/
theorem chain_nextEps_openWall_and_reach (d : ℕ)
    (ht : chainValue (d + 2) <
      nfp (fun x : O => ω ^ x) (valueIndex (chainCanon (N := d + 2) (by omega)) + 1)) :
    let E' := nfp (fun x : O => ω ^ x) (valueIndex (chainCanon (N := d + 2) (by omega)) + 1)
    svoStep d < E' ∧
      OpenWall rows E' ∧
      Stops rows E' ∧
      E' ≤ coreBound ∧
      ∀ x < E', rows 1 E' (E' + x) := by
  have hc : pattern 2 (chainCode (d + 2)) := chainCode_pattern (N := d + 2) (by omega)
  have hz : HasZeroEdge (chainCode (d + 2)) := chainCode_hasZeroEdge d
  have h := nextEps_of_positive_seed hc hz ht
  exact ⟨(svoStep_le_valueIndex_chain d).trans_lt h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end LevelUnboundedOpenWalls

/-! ### 4. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩
private def nOmegaPowOmegaPlus1 : NONote := ⟨.oadd nOmegaPlus1.val 1 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaPowOmegaSq : NONote := ⟨.oadd nOmegaSq.val 1 .zero, by decide⟩

theorem r1calc_endpoint_omega_pow_omega :
    endpoint nOmegaPowOmega.val = .oadd nOmega.val 1 nOmegaPlus1.val := by decide

theorem r1calc_interval_omega_pow_omega :
    intervalCheck nOmegaPowOmega ⟨.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩ = true := by decide

-- `endpoint (ω^(ω + 1)) = ω^(ω + 1) + (ω + 2)` and `endpoint (ω^(ω^2)) = ω^(ω^2) + (ω^2 + 2)`:
theorem r1calc_endpoint_omega_pow_omega_plus_1 :
    endpoint nOmegaPowOmegaPlus1.val =
      .oadd nOmegaPlus1.val 1 (.oadd nOne.val 1 (.oadd .zero 2 .zero)) := by decide

theorem r1calc_interval_omega_pow_omega_plus_1 :
    intervalCheck nOmegaPowOmegaPlus1
      ⟨.oadd nOmegaPlus1.val 1 (.oadd nOne.val 1 (.oadd .zero 2 .zero)), by decide⟩ = true := by
  decide

theorem r1calc_endpoint_omega_pow_omega_sq :
    endpoint nOmegaPowOmegaSq.val =
      .oadd nOmegaSq.val 1 (.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero)) := by decide

theorem r1calc_interval_omega_pow_omega_sq :
    intervalCheck nOmegaPowOmegaSq
      ⟨.oadd nOmegaSq.val 1 (.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero)), by decide⟩ =
        true := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightUniformLevels

#print axioms LogicUnity.CrossRepo.HeightUniformLevels.chainCode_hasZeroEdge
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.coreBound_eq_iSup_chainValue
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.coreBound_le_iff_chainValue_le
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.coreBound_le_oneInf_iff_chainValue_lt
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.bigTheta_lt_succ_k
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.bigTheta_strictMono_k
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.bigTheta_lt_thetaSup
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.thetaSup_isSuccLimit
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.oneInf_le_coreBound_of_uniform_stops
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.oneInf_le_coreBound_of_uniform_min1
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.oneInf_le_coreBound_of_uniform_openWall
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.coreBound_eq_oneInf_of_uniform_split
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.openWall_nfp_of_positive_seed
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.stops_nfp_of_positive_seed
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.nfp_le_coreBound_of_positive_seed
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.seedWall_reaches_of_positive_seed
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.nfp_reaches_of_positive_seed
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.nextEps_of_positive_seed
#print axioms LogicUnity.CrossRepo.HeightUniformLevels.chain_nextEps_openWall_and_reach
