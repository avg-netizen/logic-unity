import LogicUnity.CrossRepo.DotLinkSixLimitHosts
import LogicUnity.CrossRepo.DotWilkenBridgeRelativeMu
import LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower
import LogicUnity.CrossRepo.HeightStopsChainTower
import LogicUnity.CrossRepo.RelativeEdgeStopsPure
import R1Calculator

/-!
# HEIGHT (`C = W`): All-Level `firstIndex` ↔ `relTowerID` Tower Bridge, Unconditional Base-1 `nativeChainIndex` `IsLeast` & Descent Laws, and `W ≤ A ≤ C` / `A = W` Induction Reductions

Advances `ROADMAP.md` Queue 1 (**HEIGHT**, `C = W`, `Stops` and `Rich`) by unifying:
- the unconditional all-level native/relative threshold machinery (`DotLinkSixCanonicalChains`,
  `DotLinkSixRelativeMuExact`, `DotLinkSixRelativeThresholdLeast`, `DotLinkSixLimitHosts`,
  `DotWilkenBridgeRelativeMu`, `HeightStopsChainTower`), and
- the unconditional all-level relative-base Wilken tower machinery (`HeightRelBaseWilkenMuTower`).

### Main Results

1. **Unconditional Level-0 Identification (`firstIndex τ p 0 = relTowerID τ 0`) and Exact `relMuAt` Laws:**
   - `firstTop_zero_of_eps`, `firstRoot_zero_of_eps`, `firstIndex_zero_of_eps`: for every epsilon
     ordinal `ρ`, `firstTop ρ 0 = nextEps ρ * (ω + 1)`, `firstRoot ρ 0 = nextEps ρ`, and
     `firstIndex ρ p 0 = nextEps ρ`.
   - `firstIndex_zero_eq_relTowerID_zero`: for **every** Wilken base `τ ∈ E₁` (`τ = 1 ∨ IsEps τ`),
     `firstIndex τ p 0 = relTowerID τ 0` unconditionally.
   - `relMuAt_firstIndex_zero`: for every `τ ∈ E₁`, `relMuAt τ (firstIndex τ p 0) = ω`.
   - `relMuAt_firstIndex_succ`: for every `AddIndec ρ` and `d : ℕ`,
     `relMuAt ρ (firstIndex ρ p (d + 1)) = firstIndex (firstIndex ρ p (d + 1)) _ d`.
   - `relMuAt_lt_firstIndex_of_lt`: sub-threshold strict bound on `relMuAt` below `firstIndex ρ p (d + 1)`.

2. **Unconditional All-`d` Native Base-1 `nativeChainIndex` `IsLeast`, Limit-of-Epsilons, and Iterated `relMuAt` Descent:**
   - `nativeChainIndex_succ_isLeast_mu`: generalizes `NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu`
     from `d = 0` to **all `d : ℕ`** unconditionally.
   - `nativeChainIndex_succ_epsilon_cofinal` and `nativeChainIndex_succ_gt_finite_epsilon_ladder`:
     every `nativeChainIndex (d + 1)` is a limit of epsilon numbers and strictly exceeds every
     finite iterate `nextEps^[n] (nativeChainIndex d)`.
   - `nativeMuDescentPair_firstIndex`, `nativeMuDescentBase_strictStep_firstIndex`, and
     `nativeMuDescentVal_firstIndex_terminates`: exact unconditional native mirror of
     `HeightRelBaseWilkenMuTower.muDescentPair_relTowerID` — starting from `(τ, firstIndex τ p d)`
     for any `τ ∈ E₁`, iterating `(b, v) ↦ (v, relMuAt b v)` strictly ascends in the base, hits
     `firstIndex b_k _ (d - k)` at every `k ≤ d`, and terminates at `ω` at step `d + 1`.

3. **All-Level `HEIGHT` (`C = W`) Induction Bridges (explicitly conditional on one-sided `relMuAt` vs `muBase` inequalities):**
   - **Lower (`relMuAt ≤ muBase` ⇒ `W ≤ A ≤ C`):** `relTowerID_le_firstIndex_of_relMuAt_le_muBase`
     and `towerID_le_nativeChainIndex_and_W_le_A` prove `relTowerID τ d ≤ firstIndex τ p d` for all
     `τ ∈ E₁`, `d : ℕ`, hence `towerID d ≤ nativeChainIndex d` and `oneInf stdΩ ≤ A ≤ coreBound`.
   - **Upper (`muBase ≤ relMuAt` at tower points ⇒ `A ≤ W`):**
     `firstIndex_le_relTowerID_of_muBase_le_relMuAt_tower` and `nativeChainIndex_le_towerID_and_A_le_W`
     prove `firstIndex τ p d ≤ relTowerID τ d` for all `τ ∈ E₁`, `d : ℕ`, hence
     `nativeChainIndex d ≤ towerID d` and `A ≤ oneInf stdΩ`.
   - **Exact All-Level Tower Identification & `C = W` Collapse:**
     `all_level_tower_identification_and_CW_collapse` combines both to give
     `nativeChainIndex d = towerID d`, `A = oneInf stdΩ`,
     `muVal R (towerID (d + 1)) = muBase 1 (towerID (d + 1))`, and
     `coreBound = oneInf stdΩ ↔ A = coreBound ↔ ∀ d, chainValue (d + 2) < oneInf stdΩ`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightAllLevelTowerBridge

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon)
open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2 (AddIndec)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.DotWilkenHeight
  (nativeChainIndex nativeChainIndex_lt_A iSup_nativeChainIndex towerID iSup_towerID towerID_lt_W
   RelativeChainTop nativeChain_le_last relRoot relRoot_le relRoot_reaches)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence
  (HasRelKappa relKappa relKappa_spec relKappa_strictMono
   relLh relLh_eq_of_isLh isKappaIndex_strictMono)
open LogicUnity.CrossRepo.RelativeBelowEpsilon (relKappa_nextEps)
open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (addIndec_of_eps)
open LogicUnity.CrossRepo.RelativeEdgeStops (addIndec_one)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open LogicUnity.CrossRepo.NativeMuFirstLevel
  (nextEps_spec firstRelativePair_eps belowNextRelative relativeChainTop_pair le_top)
open LogicUnity.CrossRepo.DotLinkSixCanonicalChains
  (firstTop firstTop_spec firstRoot firstIndex firstIndex_spec firstIndex_one_eq_native
   native_mu_eq_first_relative_index native_firstChain_threshold)
open LogicUnity.CrossRepo.DotLinkSixRelativeWall (least_relative_chain_is_witnessed_wall)
open LogicUnity.CrossRepo.DotLinkSixRelativeMuExact (relative_first_mu_exact)
open LogicUnity.CrossRepo.DotLinkSixRelativeThresholdLeast
  (relMuAt firstIndex_succ_isLeast_relative_mu)
open LogicUnity.CrossRepo.DotLinkSixLimitHosts
  (firstIndex_base_epsilon bounded_at_firstIndex firstIndex_succ_epsilon_cofinal
   firstIndex_succ_gt_finite_epsilon_ladder)
open LogicUnity.CrossRepo.DotWilkenBridgeRelativeMu (relative_mu_eq_omega_at_nextEps)
open LogicUnity.CrossRepo.HeightRichChainUpper
  (nativeChainIndex_zero_eq_eps0 nativeChainIndex_zero_eq_towerID_zero)
open LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower
  (relTowerID relTowerID_one_eq_towerID relTowerID_zero_of_eps isEps_relTowerID isE1_relTowerID
   lt_relTowerID relTowerID_lt_infOp muBase_relTowerID_succ relTowerID_succ_isLeast_muBase)
open LogicUnity.CrossRepo.HeightStopsChainTower
  (nativeChainRoot nativeChainRoot_interleaves_chainValue iSup_nativeChainRoot_eq_coreBound)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal_le_lhVal le_kappaVal)

/-! ### 1. Unconditional Level-0 Identification (`firstIndex τ p 0 = relTowerID τ 0`) and Exact `relMuAt` Laws -/

section LevelZeroAndRelMuAt

/-- Every Wilken base `τ ∈ E₁` (`τ = 1 ∨ IsEps τ`) is additively indecomposable. -/
theorem addIndec_of_isE1 {τ : O} (hτ : IsE1 τ) : AddIndec τ :=
  hτ.elim (fun h => h ▸ addIndec_one) addIndec_of_eps

/-- `nextEps 1 = ε_ 0`. -/
theorem nextEps_one_eq_eps0 : nextEps (1 : O) = ε_ 0 := by
  have hspec := nextEps_spec (1 : O)
  have h1lt : (1 : O) < ε_ 0 := (admissible_epsilon (Ordinal.omega0_opow_epsilon 0)).1
  have hep0 : (ω : O) ^ (ε_ 0 : O) = ε_ 0 := Ordinal.omega0_opow_epsilon 0
  apply le_antisymm
  · by_contra hgt
    exact hspec.2.2 (ε_ 0) h1lt (not_le.1 hgt) hep0
  · exact epsilon_zero_le_of_omega0_opow_le hspec.2.1.le

/-- Proof-irrelevance helper: `firstIndex ρ p d` is independent of the `AddIndec ρ` witness. -/
theorem firstIndex_proof_irrel {ρ : O} (p₁ p₂ : AddIndec ρ) (d : ℕ) :
    firstIndex ρ p₁ d = firstIndex ρ p₂ d := by
  have S₁ := firstIndex_spec ρ p₁ d
  have S₂ := firstIndex_spec ρ p₂ d
  rcases lt_trichotomy (firstIndex ρ p₁ d) (firstIndex ρ p₂ d) with h | h | h
  · exact ((relKappa_strictMono S₂.1 h).ne (S₁.2.1.trans S₂.2.1.symm)).elim
  · exact h
  · exact ((relKappa_strictMono S₁.1 h).ne (S₂.2.1.trans S₁.2.1.symm)).elim

/-- For every epsilon ordinal `ρ`, `firstTop ρ 0 = nextEps ρ * (ω + 1)`. -/
theorem firstTop_zero_of_eps {ρ : O} (ep : (ω : O) ^ ρ = ρ) :
    firstTop ρ 0 = nextEps ρ * (ω + 1) := by
  have p := addIndec_of_eps ep
  have fp := firstRelativePair_eps ep
  have hpos : (0 : O) < nextEps ρ := p.pos.trans (lt_nextEps ρ)
  have hlt : nextEps ρ * ω < nextEps ρ * (ω + 1) :=
    (Ordinal.isNormal_mul_right hpos).strictMono (lt_add_one ω)
  have hmem : RelativeChainTop ρ 0 (nextEps ρ * (ω + 1)) :=
    relativeChainTop_pair hlt fp.pair
  have hleast : IsLeast {z : O | RelativeChainTop ρ 0 z} (nextEps ρ * (ω + 1)) := by
    refine ⟨hmem, ?_⟩
    rintro z ⟨f, hsm, hrel, hlast⟩
    have h01 : f 0 < f 1 := hsm (by decide : (0 : Fin 2) < 1)
    have hr01 : rel2 ρ (f 0) (f 1) := hrel 0 1 (by decide : (0 : Fin 2) ≤ 1)
    exact (fp.first_pair (f 0) (f 1) h01 hr01).trans_eq hlast
  exact (firstTop_spec p.pos 0).unique hleast

/-- For every epsilon ordinal `ρ`, `firstRoot ρ 0 = nextEps ρ`. -/
theorem firstRoot_zero_of_eps {ρ : O} (ep : (ω : O) ^ ρ = ρ) :
    firstRoot ρ 0 = nextEps ρ := by
  have fp := firstRelativePair_eps ep
  have bn := belowNextRelative ep
  unfold firstRoot
  rw [firstTop_zero_of_eps ep]
  apply le_antisymm
  · exact relRoot_le fp.reach_top
  · by_contra hlt
    have hreach := relRoot_reaches ρ (nextEps ρ * (ω + 1))
    have hbad := bn.short _ (not_le.1 hlt) _ hreach
    exact hbad.not_ge le_top

/-- **Unconditional Level-0 `firstIndex` at every epsilon base:**
`firstIndex ρ p 0 = nextEps ρ`. -/
theorem firstIndex_zero_of_eps {ρ : O} (ep : (ω : O) ^ ρ = ρ) (p : AddIndec ρ) :
    firstIndex ρ p 0 = nextEps ρ := by
  have S := firstIndex_spec ρ p 0
  have K := relKappa_nextEps p (nextEps_spec ρ)
  have heq : relKappa ρ (firstIndex ρ p 0) = relKappa ρ (nextEps ρ) := by
    rw [S.2.1, firstRoot_zero_of_eps ep, K.2]
  rcases lt_trichotomy (firstIndex ρ p 0) (nextEps ρ) with h | h | h
  · exact ((relKappa_strictMono K.1 h).ne heq).elim
  · exact h
  · exact ((relKappa_strictMono S.1 h).ne heq.symm).elim

/-- **Unconditional Level-0 `firstIndex` ↔ `relTowerID` Identification (ALL `τ ∈ E₁`):**
for every Wilken base `τ ∈ E₁` (`τ = 1 ∨ IsEps τ`), `firstIndex τ p 0 = relTowerID τ 0`. -/
theorem firstIndex_zero_eq_relTowerID_zero {R : Rows} (hR : presents (· ≤ 2) false R)
    {τ : O} (hτ : IsE1 τ) (p : AddIndec τ) :
    firstIndex τ p 0 = relTowerID τ 0 := by
  rcases hτ with rfl | hep
  · rw [firstIndex_one_eq_native hR 0 p, nativeChainIndex_zero_eq_towerID_zero hR,
      relTowerID_one_eq_towerID]
  · rw [firstIndex_zero_of_eps hep p, relTowerID_zero_of_eps hep]

/-- **Unconditional Level-0 `relMuAt` Evaluation (ALL `τ ∈ E₁`):**
`relMuAt τ (firstIndex τ p 0) = ω`. -/
theorem relMuAt_firstIndex_zero {R : Rows} (hR : presents (· ≤ 2) false R)
    {τ : O} (hτ : IsE1 τ) (p : AddIndec τ) :
    relMuAt τ (firstIndex τ p 0) = ω := by
  have hbd := bounded_at_firstIndex p 0
  have heq : firstIndex τ p 0 = nextEps τ := by
    rcases hτ with rfl | hep
    · rw [firstIndex_one_eq_native hR 0 p, nativeChainIndex_zero_eq_eps0 hR, nextEps_one_eq_eps0]
    · exact firstIndex_zero_of_eps hep p
  unfold relMuAt
  rw [heq] at hbd ⊢
  exact relative_mu_eq_omega_at_nextEps p le_rfl hbd

/-- **Unconditional All-`d` Exact `relMuAt` Evaluation at `firstIndex ρ p (d + 1)`:**
`relMuAt ρ (firstIndex ρ p (d + 1)) = firstIndex (firstIndex ρ p (d + 1)) _ d`. -/
theorem relMuAt_firstIndex_succ {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    let α := firstIndex ρ p (d + 1)
    let pα := addIndec_of_eps (firstIndex_base_epsilon p (d + 1)).2
    relMuAt ρ α = firstIndex α pα d := by
  intro α pα
  have T := firstTop_spec p.pos (d + 1)
  obtain ⟨_, root, _⟩ := firstIndex_spec ρ p (d + 1)
  have wall : RnKappaIndex.IsLh (rel1 ρ) (relKappa ρ α) (firstTop ρ (d + 1)) := by
    change RnKappaIndex.IsLh (rel1 ρ) (relKappa ρ (firstIndex ρ p (d + 1))) (firstTop ρ (d + 1))
    exact root.symm ▸ (least_relative_chain_is_witnessed_wall p.pos T).1
  unfold relMuAt
  rw [relLh_eq_of_isLh wall]
  exact relative_first_mu_exact p d

/-- **Unconditional Sub-Threshold Bound on `relMuAt`:**
for every `AddIndec ρ`, `d : ℕ`, and epsilon `β ∈ (ρ, firstIndex ρ p (d + 1))`,
`relMuAt ρ β < firstIndex β (addIndec_of_eps ep) d`. -/
theorem relMuAt_lt_firstIndex_of_lt {ρ : O} (p : AddIndec ρ) (d : ℕ) {β : O}
    (ep : (ω : O) ^ β = β) (hlo : ρ < β) (hlt : β < firstIndex ρ p (d + 1)) :
    relMuAt ρ β < firstIndex β (addIndec_of_eps ep) d := by
  by_contra hge
  push Not at hge
  exact hlt.not_ge ((firstIndex_succ_isLeast_relative_mu p d).2 ⟨ep, hlo, hge⟩)

end LevelZeroAndRelMuAt

/-! ### 2. Unconditional All-`d` Native Base-1 `nativeChainIndex` `IsLeast`, Limit-of-Epsilons, and Iterated `relMuAt` Descent -/

section NativeBaseOneAndDescent

/-- **Unconditional All-`d` `IsLeast` Characterization of `nativeChainIndex (d + 1)` via `muVal R`:**
generalizes `NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu` (`d = 0`) to every `d : ℕ`. -/
theorem nativeChainIndex_succ_isLeast_mu {R : Rows} (hR : presents (· ≤ 2) false R) (d : ℕ) :
    IsLeast
      {β : O | ∃ ep : (ω : O) ^ β = β, β < A ∧
        firstIndex β (addIndec_of_eps ep) d ≤ muVal R β}
      (nativeChainIndex (d + 1)) := by
  refine ⟨⟨(DotWilkenHeight.terminal_data_for_native_chain hR d).1,
    nativeChainIndex_lt_A (d + 1),
    (native_mu_eq_first_relative_index hR d).ge⟩, ?_⟩
  rintro β ⟨ep, hβA, hge⟩
  by_contra hlt
  push Not at hlt
  exact (native_firstChain_threshold hR hβA ep d hlt).not_ge hge

/-- **Unconditional Limit-of-Epsilons Property of `nativeChainIndex (d + 1)`:**
every `nativeChainIndex (d + 1)` (`d : ℕ`) is a limit of strictly smaller epsilon numbers. -/
theorem nativeChainIndex_succ_epsilon_cofinal {R : Rows} (hR : presents (· ≤ 2) false R) (d : ℕ) :
    ∀ j < nativeChainIndex (d + 1), ∃ η, j < η ∧ η < nativeChainIndex (d + 1) ∧ (ω : O) ^ η = η := by
  intro j hj
  rw [← firstIndex_one_eq_native hR (d + 1) addIndec_one] at hj ⊢
  obtain ⟨η, jη, hη, _, ep⟩ := firstIndex_succ_epsilon_cofinal addIndec_one d j hj
  exact ⟨η, jη, hη, ep⟩

/-- **Unconditional Finite `nextEps`-Ladder Separation between Consecutive `nativeChainIndex` Levels:**
for all `d, n : ℕ`, `nextEps^[n] (nativeChainIndex d) < nativeChainIndex (d + 1)`. -/
theorem nativeChainIndex_succ_gt_finite_epsilon_ladder {R : Rows} (hR : presents (· ≤ 2) false R)
    (d n : ℕ) :
    nextEps^[n] (nativeChainIndex d) < nativeChainIndex (d + 1) := by
  rw [← firstIndex_one_eq_native hR d addIndec_one,
      ← firstIndex_one_eq_native hR (d + 1) addIndec_one]
  exact firstIndex_succ_gt_finite_epsilon_ladder addIndec_one d n

/-- Iterated `(base, value)` pair under native `relMuAt`: `(b, v) ↦ (v, relMuAt b v)`. -/
noncomputable def nativeMuDescentPair (τ α : O) : ℕ → O × O
  | 0     => (τ, α)
  | k + 1 => let p := nativeMuDescentPair τ α k; (p.2, relMuAt p.1 p.2)

/-- Base ordinal at step `k` of the iterated native `relMuAt` descent from `(τ, α)`. -/
noncomputable def nativeMuDescentBase (τ α : O) (k : ℕ) : O := (nativeMuDescentPair τ α k).1

/-- Value ordinal at step `k` of the iterated native `relMuAt` descent from `(τ, α)`. -/
noncomputable def nativeMuDescentVal (τ α : O) (k : ℕ) : O := (nativeMuDescentPair τ α k).2

@[simp] theorem nativeMuDescentBase_zero (τ α : O) : nativeMuDescentBase τ α 0 = τ := rfl
@[simp] theorem nativeMuDescentVal_zero (τ α : O) : nativeMuDescentVal τ α 0 = α := rfl

@[simp] theorem nativeMuDescentBase_succ (τ α : O) (k : ℕ) :
    nativeMuDescentBase τ α (k + 1) = nativeMuDescentVal τ α k := rfl

@[simp] theorem nativeMuDescentVal_succ (τ α : O) (k : ℕ) :
    nativeMuDescentVal τ α (k + 1) =
      relMuAt (nativeMuDescentBase τ α k) (nativeMuDescentVal τ α k) := rfl

/-- **Unconditional Exact `k`-Step Native Descent Invariant along `firstIndex τ p d`:**
exact native mirror of `HeightRelBaseWilkenMuTower.muDescentPair_relTowerID`. -/
theorem nativeMuDescentPair_firstIndex {τ : O} (hτ : IsE1 τ) (d : ℕ) :
    ∀ k ≤ d,
      ∃ hb : IsE1 (nativeMuDescentBase τ (firstIndex τ (addIndec_of_isE1 hτ) d) k),
        nativeMuDescentVal τ (firstIndex τ (addIndec_of_isE1 hτ) d) k =
          firstIndex (nativeMuDescentBase τ (firstIndex τ (addIndec_of_isE1 hτ) d) k)
            (addIndec_of_isE1 hb) (d - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hτ, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨hb, hv⟩ := ih (Nat.le_of_succ_le hk)
    have hdk : d - k = (d - (k + 1)) + 1 := by omega
    have hval_k : nativeMuDescentVal τ (firstIndex τ (addIndec_of_isE1 hτ) d) k =
        firstIndex (nativeMuDescentBase τ (firstIndex τ (addIndec_of_isE1 hτ) d) k)
          (addIndec_of_isE1 hb) ((d - (k + 1)) + 1) := by
      rw [hv, hdk]
    have hep_next : IsEps (nativeMuDescentBase τ (firstIndex τ (addIndec_of_isE1 hτ) d) (k + 1)) := by
      rw [nativeMuDescentBase_succ, hval_k]
      exact (firstIndex_base_epsilon (addIndec_of_isE1 hb) ((d - (k + 1)) + 1)).2
    refine ⟨.inr hep_next, ?_⟩
    rw [nativeMuDescentVal_succ, hval_k]
    have hstep := relMuAt_firstIndex_succ (addIndec_of_isE1 hb) (d - (k + 1))
    dsimp only at hstep
    rw [hstep]
    have hbase_eq : nativeMuDescentBase τ (firstIndex τ (addIndec_of_isE1 hτ) d) (k + 1) =
        firstIndex (nativeMuDescentBase τ (firstIndex τ (addIndec_of_isE1 hτ) d) k)
          (addIndec_of_isE1 hb) ((d - (k + 1)) + 1) := by
      rw [nativeMuDescentBase_succ, hval_k]
    simp_rw [hbase_eq]

/-- Along the native `relMuAt` descent from `(τ, firstIndex τ p d)`, the base ordinals
strictly ascend for every `k ≤ d`. -/
theorem nativeMuDescentBase_strictStep_firstIndex {τ : O} (hτ : IsE1 τ) {d k : ℕ} (hk : k ≤ d) :
    nativeMuDescentBase τ (firstIndex τ (addIndec_of_isE1 hτ) d) k <
    nativeMuDescentBase τ (firstIndex τ (addIndec_of_isE1 hτ) d) (k + 1) := by
  obtain ⟨hb, hv⟩ := nativeMuDescentPair_firstIndex hτ d k hk
  rw [nativeMuDescentBase_succ, hv]
  exact (firstIndex_base_epsilon (addIndec_of_isE1 hb) (d - k)).1

/-- **Unconditional Exact `(d + 1)`-Step Termination at `ω`:**
starting from `(τ, firstIndex τ p d)` for any `τ ∈ E₁` and `d : ℕ`, the iterated native `relMuAt`
descent terminates at `ω` in `d + 1` steps (exact native mirror of
`HeightRelBaseWilkenMuTower.muDescentVal_relTowerID_terminates`). -/
theorem nativeMuDescentVal_firstIndex_terminates {R : Rows} (hR : presents (· ≤ 2) false R)
    {τ : O} (hτ : IsE1 τ) (d : ℕ) :
    nativeMuDescentVal τ (firstIndex τ (addIndec_of_isE1 hτ) d) (d + 1) = ω := by
  obtain ⟨hb, hv⟩ := nativeMuDescentPair_firstIndex hτ d d le_rfl
  rw [Nat.sub_self] at hv
  rw [nativeMuDescentVal_succ, hv]
  exact relMuAt_firstIndex_zero hR hb (addIndec_of_isE1 hb)

end NativeBaseOneAndDescent

/-! ### 3. All-Level `HEIGHT` (`C = W`) Induction Bridges (`firstIndex` ↔ `relTowerID`, `A` vs `W`, `C` vs `W`) -/

section AllLevelInductionBridge

/-- **All-Level Lower Induction (`relMuAt ≤ muBase` ⇒ `relTowerID τ d ≤ firstIndex τ p d`):**
completely one-sided — requires only `relMuAt τ α ≤ muBase τ α` on epsilons `α ∈ (τ, infOp τ)`. -/
theorem relTowerID_le_firstIndex_of_relMuAt_le_muBase {R : Rows} (hR : presents (· ≤ 2) false R)
    (hUpper : ∀ τ, IsE1 τ → ∀ α, τ < α → α < infOp τ → IsEps α → relMuAt τ α ≤ muBase τ α) :
    ∀ d : ℕ, ∀ τ, (hτ : IsE1 τ) → ∀ p : AddIndec τ,
      relTowerID τ d ≤ firstIndex τ p d := by
  intro d
  induction d with
  | zero =>
    intro τ hτ p
    exact (firstIndex_zero_eq_relTowerID_zero hR hτ p).ge
  | succ d ih =>
    intro τ hτ p
    by_contra hlt
    push Not at hlt
    let α := firstIndex τ p (d + 1)
    have hlo : τ < α := (firstIndex_base_epsilon p (d + 1)).1
    have hα_eps : IsEps α := (firstIndex_base_epsilon p (d + 1)).2
    have hα_inf : α < infOp τ := hlt.trans (relTowerID_lt_infOp hτ (d + 1))
    have h1 : relTowerID α d ≤ firstIndex α (addIndec_of_eps hα_eps) d :=
      ih α (.inr hα_eps) (addIndec_of_eps hα_eps)
    have h2 : firstIndex α (addIndec_of_eps hα_eps) d ≤ relMuAt τ α :=
      (relMuAt_firstIndex_succ p d).ge
    have h3 : relMuAt τ α ≤ muBase τ α := hUpper τ hτ α hlo hα_inf hα_eps
    have hmem : α ∈ {β : O | τ < β ∧ β < infOp τ ∧ IsEps β ∧ relTowerID β d ≤ muBase τ β} :=
      ⟨hlo, hα_inf, hα_eps, h1.trans (h2.trans h3)⟩
    exact hlt.not_ge ((relTowerID_succ_isLeast_muBase hτ d).2 hmem)

/-- **Consequence for `HEIGHT` (`W ≤ A ≤ C`):**
the one-sided upper bound `relMuAt ≤ muBase` gives `towerID d ≤ nativeChainIndex d` for all `d`,
hence `oneInf stdΩ ≤ A ≤ coreBound`. -/
theorem towerID_le_nativeChainIndex_and_W_le_A {R : Rows} (hR : presents (· ≤ 2) false R)
    (hUpper : ∀ τ, IsE1 τ → ∀ α, τ < α → α < infOp τ → IsEps α → relMuAt τ α ≤ muBase τ α) :
    (∀ d : ℕ, towerID d ≤ nativeChainIndex d) ∧
    oneInf stdΩ ≤ A ∧
    oneInf stdΩ ≤ coreBound := by
  have hlev : ∀ d : ℕ, towerID d ≤ nativeChainIndex d := fun d => by
    rw [← relTowerID_one_eq_towerID d, ← firstIndex_one_eq_native hR d addIndec_one]
    exact relTowerID_le_firstIndex_of_relMuAt_le_muBase hR hUpper d 1 (.inl rfl) addIndec_one
  have hWA : oneInf stdΩ ≤ A := by
    rw [← iSup_towerID, ← iSup_nativeChainIndex]
    exact Ordinal.iSup_le fun d => (hlev d).trans (Ordinal.le_iSup nativeChainIndex d)
  have hAC : A ≤ coreBound := by
    rw [← iSup_nativeChainIndex, ← iSup_nativeChainRoot_eq_coreBound hR]
    exact Ordinal.iSup_le fun d =>
      (le_kappaVal hR (nativeChainIndex_lt_A d)).trans (Ordinal.le_iSup (nativeChainRoot R) d)
  exact ⟨hlev, hWA, hWA.trans hAC⟩

/-- **All-Level Upper Induction (`muBase ≤ relMuAt` at tower points ⇒ `firstIndex τ p d ≤ relTowerID τ d`):**
completely one-sided — requires `muBase ≤ relMuAt` **only** at Wilken tower points
`relTowerID τ (d + 1)`. -/
theorem firstIndex_le_relTowerID_of_muBase_le_relMuAt_tower {R : Rows}
    (hR : presents (· ≤ 2) false R)
    (hLower : ∀ τ, IsE1 τ → ∀ d : ℕ,
      muBase τ (relTowerID τ (d + 1)) ≤ relMuAt τ (relTowerID τ (d + 1))) :
    ∀ d : ℕ, ∀ τ, (hτ : IsE1 τ) → ∀ p : AddIndec τ,
      firstIndex τ p d ≤ relTowerID τ d := by
  intro d
  induction d with
  | zero =>
    intro τ hτ p
    exact (firstIndex_zero_eq_relTowerID_zero hR hτ p).le
  | succ d ih =>
    intro τ hτ p
    let β := relTowerID τ (d + 1)
    have hlo : τ < β := lt_relTowerID hτ (d + 1)
    have hβ_eps : IsEps β := isEps_relTowerID hτ (d + 1)
    have h1 : firstIndex β (addIndec_of_eps hβ_eps) d ≤ relTowerID β d :=
      ih β (.inr hβ_eps) (addIndec_of_eps hβ_eps)
    have h2 : relTowerID β d = muBase τ β := (muBase_relTowerID_succ hτ d).symm
    have h3 : muBase τ β ≤ relMuAt τ β := hLower τ hτ d
    exact (firstIndex_succ_isLeast_relative_mu p d).2 ⟨hβ_eps, hlo, h1.trans (h2.le.trans h3)⟩

/-- **Consequence for `HEIGHT` (`A ≤ W`):**
the one-sided tower-point lower bound `muBase ≤ relMuAt` gives `nativeChainIndex d ≤ towerID d`
for all `d`, hence `A ≤ oneInf stdΩ`. -/
theorem nativeChainIndex_le_towerID_and_A_le_W {R : Rows} (hR : presents (· ≤ 2) false R)
    (hLower : ∀ τ, IsE1 τ → ∀ d : ℕ,
      muBase τ (relTowerID τ (d + 1)) ≤ relMuAt τ (relTowerID τ (d + 1))) :
    (∀ d : ℕ, nativeChainIndex d ≤ towerID d) ∧
    A ≤ oneInf stdΩ := by
  have hlev : ∀ d : ℕ, nativeChainIndex d ≤ towerID d := fun d => by
    rw [← relTowerID_one_eq_towerID d, ← firstIndex_one_eq_native hR d addIndec_one]
    exact firstIndex_le_relTowerID_of_muBase_le_relMuAt_tower hR hLower d 1 (.inl rfl) addIndec_one
  have hAW : A ≤ oneInf stdΩ := by
    rw [← iSup_nativeChainIndex, ← iSup_towerID]
    exact Ordinal.iSup_le fun d => (hlev d).trans (Ordinal.le_iSup towerID d)
  exact ⟨hlev, hAW⟩

/-- **Exact All-Level Relative Tower Identification (`firstIndex = relTowerID`):**
combining both one-sided `relMuAt`–`muBase` bounds identifies `firstIndex τ p d = relTowerID τ d`
for every `τ ∈ E₁` and every `d : ℕ`. -/
theorem firstIndex_eq_relTowerID_of_mu_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    (hUpper : ∀ τ, IsE1 τ → ∀ α, τ < α → α < infOp τ → IsEps α → relMuAt τ α ≤ muBase τ α)
    (hLower : ∀ τ, IsE1 τ → ∀ d : ℕ,
      muBase τ (relTowerID τ (d + 1)) ≤ relMuAt τ (relTowerID τ (d + 1))) :
    ∀ d : ℕ, ∀ τ, (hτ : IsE1 τ) → ∀ p : AddIndec τ,
      firstIndex τ p d = relTowerID τ d := fun d τ hτ p =>
  le_antisymm
    (firstIndex_le_relTowerID_of_muBase_le_relMuAt_tower hR hLower d τ hτ p)
    (relTowerID_le_firstIndex_of_relMuAt_le_muBase hR hUpper d τ hτ p)

/-- **Exact All-Level `A = W` Identification and `C = W` Collapse:**
under the two one-sided `relMuAt`–`muBase` bounds:
1. `nativeChainIndex d = towerID d` for every `d : ℕ`,
2. `A = oneInf stdΩ`,
3. `muVal R (towerID (d + 1)) = muBase 1 (towerID (d + 1))` for every `d : ℕ`,
4. `coreBound = oneInf stdΩ ↔ A = coreBound`,
5. `coreBound = oneInf stdΩ ↔ ∀ d : ℕ, chainValue (d + 2) < oneInf stdΩ`. -/
theorem all_level_tower_identification_and_CW_collapse {R : Rows} (hR : presents (· ≤ 2) false R)
    (hUpper : ∀ τ, IsE1 τ → ∀ α, τ < α → α < infOp τ → IsEps α → relMuAt τ α ≤ muBase τ α)
    (hLower : ∀ τ, IsE1 τ → ∀ d : ℕ,
      muBase τ (relTowerID τ (d + 1)) ≤ relMuAt τ (relTowerID τ (d + 1))) :
    (∀ d : ℕ, nativeChainIndex d = towerID d) ∧
    A = oneInf stdΩ ∧
    (∀ d : ℕ, muVal R (towerID (d + 1)) = muBase 1 (towerID (d + 1))) ∧
    (coreBound = oneInf stdΩ ↔ A = coreBound) ∧
    (coreBound = oneInf stdΩ ↔ ∀ d : ℕ, chainValue (d + 2) < oneInf stdΩ) := by
  have hlo := towerID_le_nativeChainIndex_and_W_le_A hR hUpper
  have hhi := nativeChainIndex_le_towerID_and_A_le_W hR hLower
  have hEq : ∀ d : ℕ, nativeChainIndex d = towerID d := fun d =>
    le_antisymm (hhi.1 d) (hlo.1 d)
  have hAW : A = oneInf stdΩ := le_antisymm hhi.2 hlo.2.1
  have hmu : ∀ d : ℕ, muVal R (towerID (d + 1)) = muBase 1 (towerID (d + 1)) := fun d => by
    have hm := native_mu_eq_first_relative_index hR d
    dsimp only at hm
    have heps : IsEps (nativeChainIndex (d + 1)) :=
      (DotWilkenHeight.terminal_data_for_native_chain hR d).1
    have hfi := firstIndex_eq_relTowerID_of_mu_bridge hR hUpper hLower d
      (nativeChainIndex (d + 1)) (.inr heps) (addIndec_of_eps heps)
    rw [← hEq (d + 1), hm, hfi, hEq (d + 1), ← relTowerID_one_eq_towerID (d + 1),
      muBase_relTowerID_succ (.inl rfl) d]
  have hCW_AC : coreBound = oneInf stdΩ ↔ A = coreBound := by
    rw [hAW, eq_comm]
  have hCW_cv : coreBound = oneInf stdΩ ↔ ∀ d : ℕ, chainValue (d + 2) < oneInf stdΩ := by
    constructor
    · intro hCW d
      rw [← hCW]
      exact (nativeChainRoot_interleaves_chainValue hR d).2.trans
        (HeightStopsChainTower.nativeChainRoot_stops_spec hR (d + 1)).2.2.2.2
    · intro hcv
      apply le_antisymm
      · rw [← iSup_nativeChainRoot_eq_coreBound hR]
        refine Ordinal.iSup_le fun d => ?_
        exact ((nativeChainRoot_interleaves_chainValue hR d).1.trans (hcv d)).le
      · exact hlo.2.2
  exact ⟨hEq, hAW, hmu, hCW_AC, hCW_cv⟩

end AllLevelInductionBridge

/-! ### 4. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nFour : NONote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nOmegaMul5 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 5 .zero, by decide⟩
private def nPowOmegaMul5 : NONote := ⟨.oadd nOmegaMul5.val 1 .zero, by decide⟩
private def nPowOmegaMul5End : NONote :=
  ⟨.oadd nOmegaMul5.val 1 (.oadd (.oadd .zero 1 .zero) 5 (.oadd .zero 1 .zero)), by decide⟩
private def nOmegaPow4 : NONote := ⟨.oadd nFour.val 1 .zero, by decide⟩
private def nPowOmegaPow4 : NONote := ⟨.oadd nOmegaPow4.val 1 .zero, by decide⟩
private def nPowOmegaPow4End : NONote :=
  ⟨.oadd nOmegaPow4.val 1 (.oadd nFour.val 1 nFour.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω · 5)) = ω ^ (ω · 5) + ω · 5 + 1`. -/
theorem r1calc_endpoint_pow_omega_mul5 :
    endpoint nPowOmegaMul5.val = nPowOmegaMul5End.val := by decide

theorem r1calc_interval_pow_omega_mul5 :
    intervalCheck nPowOmegaMul5 nPowOmegaMul5End = true := by decide

/-- Below `ε₀`: `endpoint (ω ^ (ω ^ 4)) = ω ^ (ω ^ 4) + ω ^ 4 + 4`. -/
theorem r1calc_endpoint_pow_omegaPow4 :
    endpoint nPowOmegaPow4.val = nPowOmegaPow4End.val := by decide

theorem r1calc_interval_pow_omegaPow4 :
    intervalCheck nPowOmegaPow4 nPowOmegaPow4End = true := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightAllLevelTowerBridge

#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.addIndec_of_isE1
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.nextEps_one_eq_eps0
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.firstIndex_proof_irrel
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.firstTop_zero_of_eps
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.firstRoot_zero_of_eps
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.firstIndex_zero_of_eps
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.firstIndex_zero_eq_relTowerID_zero
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.relMuAt_firstIndex_zero
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.relMuAt_firstIndex_succ
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.relMuAt_lt_firstIndex_of_lt
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.nativeChainIndex_succ_isLeast_mu
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.nativeChainIndex_succ_epsilon_cofinal
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.nativeChainIndex_succ_gt_finite_epsilon_ladder
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.nativeMuDescentPair_firstIndex
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.nativeMuDescentBase_strictStep_firstIndex
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.nativeMuDescentVal_firstIndex_terminates
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.relTowerID_le_firstIndex_of_relMuAt_le_muBase
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.towerID_le_nativeChainIndex_and_W_le_A
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.firstIndex_le_relTowerID_of_muBase_le_relMuAt_tower
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.nativeChainIndex_le_towerID_and_A_le_W
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.firstIndex_eq_relTowerID_of_mu_bridge
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.all_level_tower_identification_and_CW_collapse
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.r1calc_endpoint_pow_omega_mul5
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.r1calc_interval_pow_omega_mul5
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.r1calc_endpoint_pow_omegaPow4
#print axioms LogicUnity.CrossRepo.HeightAllLevelTowerBridge.r1calc_interval_pow_omegaPow4
