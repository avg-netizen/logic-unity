import LogicUnity.CrossRepo.HeightRelStopsThirdEps
import LogicUnity.CrossRepo.HeightAllLevelTowerBridge
import LogicUnity.CrossRepo.HeightStopsTransfiniteOrbit
import LogicUnity.CrossRepo.DotWilkenHeightPureAgreement
import R1Calculator.Correctness

/-!
# HEIGHT (`Stops`, `C = W`): All-Base Relative `RelStops` Classification Through `chainCut ρ`,
Unconditional `firstRoot`/`relNextEpsRoot` `RelStops` Tower, Base-1 Equivalence `RelStops 1 ↔ Stops R`,
and Relative `chainCut τ = infOp τ` (`RelC = RelW`) Bridge

Target: `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, **Stops** priority).

Advances `HeightRelStopsThirdEps` (which classified `RelStops ρ` through the third epsilon number
above `ρ`) all the way to the full relative chain cut `chainCut ρ = ⨆ d, firstTop ρ d` for every
additively indecomposable base `ρ`, connects `RelStops 1` directly to pure `Stops R` below and at
`coreBound`, and lifts the `HeightAllLevelTowerBridge` / `HeightStopsTransfiniteOrbit` `C = W`
equivalences from base `1` to every Wilken base `τ ∈ E₁`.

### Main Results (all sorry-free, zero `native_decide`, standard axioms only)

1. **Exact `RelStops ρ`–`Min1 (rel1 ρ)`–`relKappa ρ` Classification on `[0, chainCut ρ]`
   (unconditional, arbitrary `AddIndec ρ`):**
   - `relStops_chainCut`: `Order.IsSuccLimit (chainCut ρ)`, `Min1 (rel1 ρ) (chainCut ρ)`, and
     `RelStops ρ (chainCut ρ)`.
   - `exists_unique_relKappa_eq_of_min1_lt_chainCut`: every `rel1 ρ`-minimal ordinal below
     `chainCut ρ` is uniquely `relKappa ρ ξ` for some `ξ < indexCut ρ p`.
   - `relKappa_isSuccLimit_iff_lt_indexCut`: for `ξ < indexCut ρ p`,
     `IsSuccLimit (relKappa ρ ξ) ↔ IsSuccLimit ξ`.
   - `relStops_le_chainCut_iff` and `relStops_pos_lt_chainCut_iff_omega_mul`: exact
     classification of all `RelStops ρ` points on `[0, chainCut ρ]` and exact `(0, indexCut ρ p)`
     `ω * η` parameterization on `(0, chainCut ρ)`.
   - `relStops_iff_min1_of_isSuccLimit_le_chainCut`: for every limit `L ≤ chainCut ρ`,
     `RelStops ρ L ↔ Min1 (rel1 ρ) L`.

2. **Unconditional All-Level `firstRoot` / `relNextEpsRoot` `RelStops` Tower & `nextEpsLimit`
   Closure (arbitrary `AddIndec ρ`):**
   - `relLh_firstRoot_eq_firstTop` and `firstRoot_lt_firstTop_and_not_relStops_firstTop`:
     `relLh ρ (firstRoot ρ d) = firstTop ρ d`, `firstRoot ρ d < firstTop ρ d`, and `firstTop ρ d`
     fails both `Min1 (rel1 ρ)` and `RelStops ρ`.
   - `firstRoot_stops_spec`, `firstRoot_strictMono`, `iSup_firstRoot_eq_chainCut`: every
     `firstRoot ρ d` is a limit `Min1 (rel1 ρ)` and `RelStops ρ` point strictly below `chainCut ρ`,
     strictly increasing with supremum `chainCut ρ`.
   - `relNextEpsRoot ρ p d := relKappa ρ (nextEps (firstIndex ρ p d))` satisfies
     `firstTop ρ d < relNextEpsRoot ρ p d < firstRoot ρ (d + 1)` with `IsSuccLimit`, `Min1`, and
     `RelStops ρ` unconditionally at every level `d : ℕ`.
   - `nextEpsLimit_le_firstIndex_succ`, `nextEpsLimit_lt_indexCut`,
     `nextEpsLimit_iterate_lt_indexCut`: `indexCut ρ p` is closed under `nextEpsLimit` and all
     finite iterates `nextEpsLimit^[n] α = nextEpsIter α (ω * n)`.

3. **Exact Base-1 Equivalence `RelStops 1` ↔ Pure `Stops R` (unconditional):**
   - `relStops_one_iff_stops_of_le_coreBound`: for `L ≤ coreBound`, `RelStops 1 L ↔ Stops R L`.
   - `stops_iff_le_coreBound_and_relStops_one`: for every ordinal `L`,
     `Stops R L ↔ L ≤ coreBound ∧ RelStops 1 L`.
   - `relStops_one_coreBound`: `RelStops 1 coreBound ∧ Stops R coreBound`.

4. **Relative `HEIGHT` (`chainCut τ = infOp τ`, i.e. `RelC = RelW`) for Every Wilken Base
   `τ ∈ E₁`:**
   - `relStops_relTowerID_zero`: unconditionally for every `τ ∈ E₁`,
     `firstRoot τ 0 = relTowerID τ 0`, `RelStops τ (relTowerID τ 0)`, and
     `relTowerID τ 0 < chainCut τ`.
   - `relStops_infOp_of_cofinal_relStops` and
     `relStops_infOp_iff_forall_m_exists_min1_gt_relTowerID_of_le_chainCut`: cofinal
     `RelStops τ` / `Min1 (rel1 τ)` characterization of `RelStops τ (infOp τ)`.
   - `chainCut_le_infOp_iff_forall_firstTop_lt`: `chainCut τ ≤ infOp τ ↔ ∀ d, firstTop τ d < infOp τ`.
   - `indexCut_eq_infOp_and_relCW_collapse_of_mu_bridge`: conditional on the two one-sided
     `relMuAt`–`muBase` bounds of `HeightAllLevelTowerBridge`, for every `τ ∈ E₁`,
     `indexCut τ p = infOp τ ≤ chainCut τ`,
     `chainCut τ = infOp τ ↔ indexCut τ p = chainCut τ ↔ ∀ d, firstTop τ d < infOp τ`, and
     `chainCut τ = infOp τ → RelStops τ (infOp τ)`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightRelStopsChainCut

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A rel1 rel2 rel1_refl rel2_le_rel1)
open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2 (AddIndec)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh BoundedReach)
open LogicUnity.CrossRepo.DotWilkenHeight (nativeChainLast nativeChain_le_last relRoot relRoot_le)
open LogicUnity.CrossRepo.DotWilkenHeightPure (native_pure)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence
  (HasRelKappa relKappa relLh relKappa_zero relKappa_succ relKappa_limit relKappa_min1
   relKappa_mono relKappa_strictMono relKappa_eq_of_isKappaIndex exists_isKappaIndex_of_min1
   boundedReach_of_lt_hasRelKappa relLh_eq_of_isLh relLh_lt_relKappa_of_lt)
open LogicUnity.CrossRepo.RelativeBelowEpsilon (eps_isSuccLimit)
open LogicUnity.CrossRepo.RelativeEdgeStops (addIndec_one)
open LogicUnity.CrossRepo.DotLinkSixRelativeWall (least_relative_chain_is_witnessed_wall)
open LogicUnity.CrossRepo.DotLinkSixCanonicalChains
  (firstTop firstTop_spec firstRoot firstIndex firstIndex_spec first_roots_walls_interlace
   firstIndex_strictMono firstRoot_one_eq_native)
open LogicUnity.CrossRepo.DotLinkSixRelativeChainCut
  (indexCut chainCut index_lt_cut top_strictMono top_lt_cut indexCut_isSuccLimit
   has_before_indexCut kappa_indexCut_eq_chainCut base_one_cuts indexCut_le_chainCut)
open LogicUnity.CrossRepo.DotLinkSixLimitHosts
  (firstIndex_base_epsilon firstIndex_succ_gt_nextEps firstIndex_succ_gt_finite_epsilon_ladder)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.HeightStopsNextEpsTower (nextEpsLimit)
open LogicUnity.CrossRepo.HeightStopsNextEpsIter (nextEpsIter nextEpsLimit_iterate_eq_mul_omega0)
open LogicUnity.CrossRepo.HeightStopsEpsilonBoundary (RelStops relStops_iSup)
open LogicUnity.CrossRepo.HeightRelStopsThirdEps
  (relStops_zero isSuccLimit_of_relStops_pos min1_of_relStops relStops_relKappa_of_isSuccLimit
   not_relStops_in_rel_component_gap relStops_pos_lt_relKappa_iff_omega_mul)
open LogicUnity.CrossRepo.DotLinkSixRelativeThresholdLeast (relMuAt)
open LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower
  (relTowerID relTowerID_one_eq_towerID relTowerID_zero_of_eps isEps_infOp
   relTowerID_lt_infOp iSup_relTowerID_eq_infOp)
open LogicUnity.CrossRepo.HeightAllLevelTowerBridge
  (firstRoot_zero_of_eps firstIndex_zero_eq_relTowerID_zero firstIndex_eq_relTowerID_of_mu_bridge
   nextEps_one_eq_eps0)
open LogicUnity.CrossRepo.RelativeBelowEpsilon (relKappa_nextEps)
open LogicUnity.CrossRepo.NativeMuFirstLevel (nextEps_spec)
open LogicUnity.CrossRepo.RoadmapHeight (Stops stops_upper)

/-! ### Section 1: Exact `RelStops ρ`–`Min1 (rel1 ρ)`–`relKappa ρ` Classification on `[0, chainCut ρ]` -/

section ChainCutClassification

/-- At any additively indecomposable base `ρ`, `chainCut ρ` is a limit ordinal satisfying
`Min1 (rel1 ρ)` and `RelStops ρ`. -/
theorem relStops_chainCut {ρ : O} (p : AddIndec ρ) :
    IsSuccLimit (chainCut ρ) ∧ Min1 (rel1 ρ) (chainCut ρ) ∧ RelStops ρ (chainCut ρ) := by
  have hK := relStops_relKappa_of_isSuccLimit (indexCut_isSuccLimit p)
    (fun η hη => has_before_indexCut p hη)
  rw [(kappa_indexCut_eq_chainCut p).2] at hK
  exact ⟨hK.2.1, hK.2.2.1, hK.2.2.2⟩

/-- Every `rel1 ρ`-minimal ordinal strictly below `chainCut ρ` is uniquely of the form
`relKappa ρ ξ` for some `ξ < indexCut ρ p`. -/
theorem exists_unique_relKappa_eq_of_min1_lt_chainCut {ρ L : O} (p : AddIndec ρ)
    (hL : L < chainCut ρ) (hmin : Min1 (rel1 ρ) L) :
    ∃! ξ : O, ξ < indexCut ρ p ∧ relKappa ρ ξ = L := by
  obtain ⟨ξ, _, hIξ⟩ := exists_isKappaIndex_of_min1 hmin
  have hKξ : relKappa ρ ξ = L := relKappa_eq_of_isKappaIndex hIξ
  have hξ_lt : ξ < indexCut ρ p := by
    by_contra! hge
    have hle : relKappa ρ (indexCut ρ p) ≤ relKappa ρ ξ := relKappa_mono ⟨L, hIξ⟩ hge
    rw [(kappa_indexCut_eq_chainCut p).2, hKξ] at hle
    exact hL.not_ge hle
  refine ⟨ξ, ⟨hξ_lt, hKξ⟩, ?_⟩
  rintro ξ' ⟨hξ'_lt, hKξ'⟩
  rcases lt_trichotomy ξ' ξ with hlt | heq | hgt
  · exact ((relKappa_strictMono (has_before_indexCut p hξ_lt) hlt).ne (hKξ'.trans hKξ.symm)).elim
  · exact heq
  · exact ((relKappa_strictMono (has_before_indexCut p hξ'_lt) hgt).ne (hKξ.trans hKξ'.symm)).elim

/-- For every `ξ < indexCut ρ p`, `relKappa ρ ξ` is a limit ordinal if and only if `ξ` is. -/
theorem relKappa_isSuccLimit_iff_lt_indexCut {ρ ξ : O} (p : AddIndec ρ)
    (hξ : ξ < indexCut ρ p) :
    IsSuccLimit (relKappa ρ ξ) ↔ IsSuccLimit ξ := by
  constructor
  · intro hlimK
    rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with rfl | ⟨γ, rfl⟩ | hlim
    · rw [relKappa_zero] at hlimK
      exact (Order.not_isSuccLimit_bot hlimK).elim
    · exfalso
      have hγ : γ < indexCut ρ p := (Order.lt_succ γ).trans hξ
      have hHγ : HasRelKappa ρ γ := has_before_indexCut p hγ
      have hBγ : BoundedReach (rel1 ρ) (relKappa ρ γ) :=
        boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 hγ
      have hsucc : relKappa ρ (Order.succ γ) = relLh ρ (relKappa ρ γ) + 1 := by
        rw [Order.succ_eq_add_one]
        exact relKappa_succ p.pos hHγ hBγ
      rw [hsucc, ← Order.succ_eq_add_one] at hlimK
      exact Order.not_isSuccLimit_succ _ hlimK
    · exact hlim
  · intro hlim
    exact (relStops_relKappa_of_isSuccLimit hlim
      (fun η hη => has_before_indexCut p (hη.trans hξ))).2.1

/-- **Exact `RelStops ρ` classification on `[0, chainCut ρ]`:**
for any `AddIndec ρ` and `L ≤ chainCut ρ`, `RelStops ρ L` holds iff `L = 0`, `L = chainCut ρ`,
or `L = relKappa ρ ξ` for a unique limit `ξ < indexCut ρ p`. -/
theorem relStops_le_chainCut_iff {ρ L : O} (p : AddIndec ρ) (hL : L ≤ chainCut ρ) :
    RelStops ρ L ↔
      L = 0 ∨ L = chainCut ρ ∨
        ∃! ξ : O, ξ < indexCut ρ p ∧ IsSuccLimit ξ ∧ relKappa ρ ξ = L := by
  constructor
  · intro hS
    rcases eq_zero_or_pos L with rfl | hpos
    · exact .inl rfl
    · rcases hL.eq_or_lt with rfl | hlt
      · exact .inr (.inl rfl)
      · right; right
        have hlimL : IsSuccLimit L := isSuccLimit_of_relStops_pos hpos hS
        have hminL : Min1 (rel1 ρ) L := min1_of_relStops hS
        obtain ⟨ξ, ⟨hξlt, hKξ⟩, huniq⟩ :=
          exists_unique_relKappa_eq_of_min1_lt_chainCut p hlt hminL
        have hξlim : IsSuccLimit ξ :=
          (relKappa_isSuccLimit_iff_lt_indexCut p hξlt).1 (hKξ.symm ▸ hlimL)
        refine ⟨ξ, ⟨hξlt, hξlim, hKξ⟩, ?_⟩
        rintro ξ' ⟨hξ'lt, _, hKξ'⟩
        exact huniq ξ' ⟨hξ'lt, hKξ'⟩
  · rintro (rfl | rfl | ⟨ξ, ⟨hξlt, hξlim, rfl⟩, _⟩)
    · exact relStops_zero ρ
    · exact (relStops_chainCut p).2.2
    · exact (relStops_relKappa_of_isSuccLimit hξlim
        (fun η hη => has_before_indexCut p (hη.trans hξlt))).2.2.2

/-- **Exact `RelStops ρ ↔ Min1 (rel1 ρ)` equivalence for all limit ordinals `L ≤ chainCut ρ`.** -/
theorem relStops_iff_min1_of_isSuccLimit_le_chainCut {ρ L : O} (p : AddIndec ρ)
    (hL : L ≤ chainCut ρ) (hlim : IsSuccLimit L) :
    RelStops ρ L ↔ Min1 (rel1 ρ) L := by
  constructor
  · exact min1_of_relStops
  · intro hmin
    rcases hL.eq_or_lt with rfl | hlt
    · exact (relStops_chainCut p).2.2
    · obtain ⟨ξ, ⟨hξlt, hKξ⟩, _⟩ :=
        exists_unique_relKappa_eq_of_min1_lt_chainCut p hlt hmin
      have hξlim : IsSuccLimit ξ :=
        (relKappa_isSuccLimit_iff_lt_indexCut p hξlt).1 (hKξ.symm ▸ hlim)
      rw [← hKξ]
      exact (relStops_relKappa_of_isSuccLimit hξlim
        (fun η hη => has_before_indexCut p (hη.trans hξlt))).2.2.2

/-- **Exact `(0, indexCut ρ p)` parameterization of positive `RelStops ρ` points below `chainCut ρ`:**
for every `0 < L < chainCut ρ`, `RelStops ρ L ↔ ∃! η, 0 < η ∧ ω * η < indexCut ρ p ∧ relKappa ρ (ω * η) = L`. -/
theorem relStops_pos_lt_chainCut_iff_omega_mul {ρ L : O} (p : AddIndec ρ)
    (hpos : 0 < L) (hL : L < chainCut ρ) :
    RelStops ρ L ↔ ∃! η : O, 0 < η ∧ ω * η < indexCut ρ p ∧ relKappa ρ (ω * η) = L := by
  have hK := kappa_indexCut_eq_chainCut p
  exact relStops_pos_lt_relKappa_iff_omega_mul p.pos hK.1 hpos (hK.2.symm ▸ hL)

end ChainCutClassification

/-! ### Section 2: Unconditional All-Level `firstRoot` / `relNextEpsRoot` `RelStops` Tower & `nextEpsLimit` Closure -/

section FirstRootAndNextEpsTower

/-- At every `AddIndec ρ` and level `d : ℕ`, `relLh ρ (firstRoot ρ d) = firstTop ρ d`. -/
theorem relLh_firstRoot_eq_firstTop {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    relLh ρ (firstRoot ρ d) = firstTop ρ d :=
  relLh_eq_of_isLh (least_relative_chain_is_witnessed_wall p.pos (firstTop_spec p.pos d)).1

/-- At every `AddIndec ρ` and level `d : ℕ`, `firstRoot ρ d < firstTop ρ d`, and `firstTop ρ d`
fails both `Min1 (rel1 ρ)` and `RelStops ρ`. -/
theorem firstRoot_lt_firstTop_and_not_relStops_firstTop {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    firstRoot ρ d < firstTop ρ d ∧
      ¬ Min1 (rel1 ρ) (firstTop ρ d) ∧
      ¬ RelStops ρ (firstTop ρ d) := by
  obtain ⟨f, hS, hE, hlast⟩ := (firstTop_spec p.pos d).1
  have h0_lt_last : (0 : Fin (d + 2)) < nativeChainLast (n := d) := by
    change 0 < d + 1
    exact Nat.succ_pos d
  have hf0_lt : f 0 < firstTop ρ d := hlast ▸ hS h0_lt_last
  have h1 : rel1 ρ (f 0) (firstTop ρ d) :=
    hlast ▸ rel2_le_rel1 (hE 0 (nativeChainLast (n := d)) (nativeChain_le_last 0))
  have hroot_lt : firstRoot ρ d < firstTop ρ d := (relRoot_le h1).trans_lt hf0_lt
  have hK := firstIndex_spec ρ p d
  have hB : BoundedReach (rel1 ρ) (relKappa ρ (firstIndex ρ p d)) :=
    boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 (index_lt_cut p d)
  have hgap := not_relStops_in_rel_component_gap p.pos hB
    (hK.2.1.symm ▸ hroot_lt) (by rw [hK.2.1, relLh_firstRoot_eq_firstTop p d])
  exact ⟨hroot_lt, hgap.1, hgap.2⟩

/-- Every canonical relative chain root `firstRoot ρ d` is a limit `Min1 (rel1 ρ)` and `RelStops ρ`
ordinal strictly below `chainCut ρ`. -/
theorem firstRoot_stops_spec {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    IsSuccLimit (firstRoot ρ d) ∧
      Min1 (rel1 ρ) (firstRoot ρ d) ∧
      RelStops ρ (firstRoot ρ d) ∧
      firstRoot ρ d < chainCut ρ := by
  have hK := firstIndex_spec ρ p d
  have hlimI : IsSuccLimit (firstIndex ρ p d) :=
    eps_isSuccLimit (firstIndex_base_epsilon p d).2
  have hS := relStops_relKappa_of_isSuccLimit hlimI
    (fun η hη => has_before_indexCut p (hη.trans (index_lt_cut p d)))
  rw [hK.2.1] at hS
  have hlt : firstRoot ρ d < chainCut ρ :=
    (firstRoot_lt_firstTop_and_not_relStops_firstTop p d).1.trans (top_lt_cut p.pos d)
  exact ⟨hS.2.1, hS.2.2.1, hS.2.2.2, hlt⟩

/-- `firstRoot ρ` is strictly monotone in `d : ℕ`. -/
theorem firstRoot_strictMono {ρ : O} (p : AddIndec ρ) : StrictMono (firstRoot ρ) :=
  strictMono_nat_of_lt_succ fun d =>
    (firstRoot_lt_firstTop_and_not_relStops_firstTop p d).1.trans
      (first_roots_walls_interlace p.pos d).1

/-- The canonical relative chain roots `firstRoot ρ d` have supremum `chainCut ρ`. -/
theorem iSup_firstRoot_eq_chainCut {ρ : O} (p : AddIndec ρ) :
    (⨆ d : ℕ, firstRoot ρ d) = chainCut ρ := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun d => (firstRoot_stops_spec p d).2.2.2.le
  · exact Ordinal.iSup_le fun d =>
      (first_roots_walls_interlace p.pos d).1.le.trans (Ordinal.le_iSup (firstRoot ρ) (d + 1))

/-- The relative `nextEps` root immediately above `firstIndex ρ p d`:
`relKappa ρ (nextEps (firstIndex ρ p d))`. -/
noncomputable def relNextEpsRoot (ρ : O) (p : AddIndec ρ) (d : ℕ) : O :=
  relKappa ρ (nextEps (firstIndex ρ p d))

/-- **Unconditional all-base, all-level strict interlacing `RelStops ρ` witness:**
for every `AddIndec ρ` and `d : ℕ`, `relNextEpsRoot ρ p d` is a limit `Min1 (rel1 ρ)` and
`RelStops ρ` ordinal strictly between `firstTop ρ d` and `firstRoot ρ (d + 1)`. -/
theorem relNextEpsRoot_stops_spec {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    firstTop ρ d < relNextEpsRoot ρ p d ∧
      relNextEpsRoot ρ p d < firstRoot ρ (d + 1) ∧
      IsSuccLimit (relNextEpsRoot ρ p d) ∧
      Min1 (rel1 ρ) (relNextEpsRoot ρ p d) ∧
      RelStops ρ (relNextEpsRoot ρ p d) := by
  let e := nextEps (firstIndex ρ p d)
  have hlt_next : firstIndex ρ p d < e := lt_nextEps (firstIndex ρ p d)
  have he_lt_succ : e < firstIndex ρ p (d + 1) :=
    firstIndex_succ_gt_nextEps p d (firstIndex_strictMono ρ p (Nat.lt_succ_self d))
  have he_lt_cut : e < indexCut ρ p := he_lt_succ.trans (index_lt_cut p (d + 1))
  have hHe : HasRelKappa ρ e := has_before_indexCut p he_lt_cut
  have hlo : firstTop ρ d < relNextEpsRoot ρ p d := by
    have h1 := relLh_lt_relKappa_of_lt p.pos hHe hlt_next
    rw [(firstIndex_spec ρ p d).2.1, relLh_firstRoot_eq_firstTop p d] at h1
    exact h1
  have hhi : relNextEpsRoot ρ p d < firstRoot ρ (d + 1) := by
    rw [← (firstIndex_spec ρ p (d + 1)).2.1]
    exact relKappa_strictMono (firstIndex_spec ρ p (d + 1)).1 he_lt_succ
  have hS := relStops_relKappa_of_isSuccLimit (eps_isSuccLimit (nextEps_isEps _))
    (fun η hη => has_before_indexCut p (hη.trans he_lt_cut))
  exact ⟨hlo, hhi, hS.2.1, hS.2.2.1, hS.2.2.2⟩

/-- Helper: `nextEps` is monotone. -/
private theorem nextEps_mono {a b : O} (hab : a ≤ b) : nextEps a ≤ nextEps b :=
  nextEps_le_of_lt_eps (hab.trans_lt (lt_nextEps b)) (nextEps_isEps b)

/-- Helper: `nextEps^[n]` is monotone for every `n : ℕ`. -/
private theorem nextEps_iterate_mono (n : ℕ) {a b : O} (hab : a ≤ b) :
    nextEps^[n] a ≤ nextEps^[n] b := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact nextEps_mono ih

/-- Unconditional all-base bound: `nextEpsLimit (firstIndex ρ p d) ≤ firstIndex ρ p (d + 1)`. -/
theorem nextEpsLimit_le_firstIndex_succ {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    nextEpsLimit (firstIndex ρ p d) ≤ firstIndex ρ p (d + 1) :=
  Ordinal.iSup_le fun n => (firstIndex_succ_gt_finite_epsilon_ladder p d n).le

/-- `indexCut ρ p` is unconditionally closed under `nextEpsLimit`. -/
theorem nextEpsLimit_lt_indexCut {ρ α : O} (p : AddIndec ρ) (hα : α < indexCut ρ p) :
    nextEpsLimit α < indexCut ρ p := by
  obtain ⟨d, hαd⟩ := Ordinal.lt_iSup_iff.1 hα
  have hle : nextEpsLimit α ≤ nextEpsLimit (firstIndex ρ p d) :=
    Ordinal.iSup_le fun n =>
      (nextEps_iterate_mono n hαd.le).trans (Ordinal.le_iSup (fun k : ℕ => nextEps^[k] (firstIndex ρ p d)) n)
  exact (hle.trans (nextEpsLimit_le_firstIndex_succ p d)).trans_lt (index_lt_cut p (d + 1))

/-- `indexCut ρ p` is unconditionally closed under every finite iterate
`nextEpsLimit^[n] α = nextEpsIter α (ω * n)`. -/
theorem nextEpsLimit_iterate_lt_indexCut {ρ α : O} (p : AddIndec ρ)
    (hα : α < indexCut ρ p) (n : ℕ) :
    nextEpsLimit^[n] α < indexCut ρ p ∧ nextEpsIter α (ω * (n : O)) < indexCut ρ p := by
  have hiter : nextEpsLimit^[n] α < indexCut ρ p := by
    induction n with
    | zero => simpa using hα
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact nextEpsLimit_lt_indexCut p ih
  exact ⟨hiter, (nextEpsLimit_iterate_eq_mul_omega0 α n) ▸ hiter⟩

end FirstRootAndNextEpsTower

/-! ### Section 3: Exact Base-1 Equivalence `RelStops 1` ↔ Pure `Stops R` -/

section BaseOneEquivalence

/-- Below and at `coreBound`, base-1 relative `RelStops 1` coincides identically with pure `Stops R`. -/
theorem relStops_one_iff_stops_of_le_coreBound {R : Rows} (hR : presents (· ≤ 2) false R)
    {L : O} (hL : L ≤ coreBound) :
    RelStops 1 L ↔ Stops R L := by
  constructor
  · intro hS x hx
    obtain ⟨y, hxy, hyL, hnr⟩ := hS x hx
    refine ⟨y, hxy, hyL, fun hr => hnr ?_⟩
    exact (native_pure hR (by decide) (by decide) (hx.trans_le hL) (hyL.trans_le hL)).1.2 hr
  · intro hS x hx
    obtain ⟨y, hxy, hyL, hnr⟩ := hS x hx
    refine ⟨y, hxy, hyL, fun hr => hnr ?_⟩
    exact (native_pure hR (by decide) (by decide) (hx.trans_le hL) (hyL.trans_le hL)).1.1 hr

/-- For every ordinal `L`, pure `Stops R L` holds iff `L ≤ coreBound` and `RelStops 1 L`. -/
theorem stops_iff_le_coreBound_and_relStops_one {R : Rows} (hR : presents (· ≤ 2) false R) (L : O) :
    Stops R L ↔ L ≤ coreBound ∧ RelStops 1 L :=
  ⟨fun hS => ⟨stops_upper hR L hS, (relStops_one_iff_stops_of_le_coreBound hR (stops_upper hR L hS)).2 hS⟩,
   fun ⟨hL, hS⟩ => (relStops_one_iff_stops_of_le_coreBound hR hL).1 hS⟩

/-- `coreBound` satisfies both `RelStops 1` and pure `Stops R`. -/
theorem relStops_one_coreBound {R : Rows} (hR : presents (· ≤ 2) false R) :
    RelStops 1 coreBound ∧ Stops R coreBound := by
  have h1 : RelStops 1 coreBound := by
    rw [← (base_one_cuts hR addIndec_one).2]
    exact (relStops_chainCut addIndec_one).2.2
  exact ⟨h1, (relStops_one_iff_stops_of_le_coreBound hR le_rfl).1 h1⟩

end BaseOneEquivalence

/-! ### Section 4: Relative `HEIGHT` (`chainCut τ = infOp τ`, i.e. `RelC = RelW`) for Every Wilken Base `τ ∈ E₁` -/

section RelativeHeightBridge

/-- **Unconditional level-0 `RelStops τ` at `relTowerID τ 0` for every Wilken base `τ ∈ E₁`:**
`firstRoot τ 0 = relTowerID τ 0`, `RelStops τ (relTowerID τ 0)`, and `relTowerID τ 0 < chainCut τ`. -/
theorem relStops_relTowerID_zero {R : Rows} (hR : presents (· ≤ 2) false R)
    {τ : O} (hτ : IsE1 τ) (p : AddIndec τ) :
    firstRoot τ 0 = relTowerID τ 0 ∧
      RelStops τ (relTowerID τ 0) ∧
      relTowerID τ 0 < chainCut τ := by
  have hroot_eq : firstRoot τ 0 = relTowerID τ 0 := by
    rcases hτ with rfl | hτ_eps
    · have hI0 : firstIndex 1 p 0 = relTowerID 1 0 :=
        firstIndex_zero_eq_relTowerID_zero hR (.inl rfl) p
      have hT0 : relTowerID 1 0 = nextEps 1 := by
        rw [relTowerID_one_eq_towerID 0, nextEps_one_eq_eps0]
        exact (HeightRichChainUpper.nativeChainIndex_zero_eq_towerID_zero hR).symm.trans
          (HeightRichChainUpper.nativeChainIndex_zero_eq_eps0 hR)
      rw [← (firstIndex_spec 1 p 0).2.1, hI0, hT0]
      exact (relKappa_nextEps p (nextEps_spec 1)).2
    · rw [firstRoot_zero_of_eps hτ_eps, relTowerID_zero_of_eps hτ_eps]
  have hspec := firstRoot_stops_spec p 0
  rw [hroot_eq] at hspec
  exact ⟨hroot_eq, hspec.2.2.1, hspec.2.2.2⟩

/-- Sufficient cofinality criterion for `RelStops τ (infOp τ)` at any base `τ`. -/
theorem relStops_infOp_of_cofinal_relStops {τ : O}
    (h : ∀ m : ℕ, ∃ L : O, relTowerID τ m < L ∧ L < infOp τ ∧ RelStops τ L) :
    RelStops τ (infOp τ) := by
  choose f hf_gt hf_lt hf_st using h
  have hsup : (⨆ m : ℕ, f m) = infOp τ := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => (hf_lt m).le
    · rw [← iSup_relTowerID_eq_infOp τ]
      exact Ordinal.iSup_le fun m => (hf_gt m).le.trans (Ordinal.le_iSup f m)
  rw [← hsup]
  exact relStops_iSup hf_st

/-- Whenever `infOp τ ≤ chainCut τ`, `RelStops τ (infOp τ)` is equivalent to having a
`rel1 τ`-minimal ordinal strictly inside `(relTowerID τ m, infOp τ)` for every `m : ℕ`. -/
theorem relStops_infOp_iff_forall_m_exists_min1_gt_relTowerID_of_le_chainCut
    {τ : O} (hτ : IsE1 τ) (p : AddIndec τ) (hle : infOp τ ≤ chainCut τ) :
    RelStops τ (infOp τ) ↔
      ∀ m : ℕ, ∃ L : O, relTowerID τ m < L ∧ L < infOp τ ∧ Min1 (rel1 τ) L := by
  constructor
  · intro hS m
    have hmlt : relTowerID τ m < infOp τ := relTowerID_lt_infOp hτ m
    rcases hle.eq_or_lt with heq | hlt_cut
    · rw [heq, ← iSup_firstRoot_eq_chainCut p] at hmlt
      obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.1 hmlt
      have hspec := firstRoot_stops_spec p d
      exact ⟨firstRoot τ d, hd, heq ▸ hspec.2.2.2, hspec.2.1⟩
    · have hmin : Min1 (rel1 τ) (infOp τ) := min1_of_relStops hS
      obtain ⟨ξ, ⟨hξcut, hKξ⟩, _⟩ :=
        exists_unique_relKappa_eq_of_min1_lt_chainCut p hlt_cut hmin
      have hξlim : IsSuccLimit ξ :=
        (relKappa_isSuccLimit_iff_lt_indexCut p hξcut).1
          (hKξ.symm ▸ eps_isSuccLimit (isEps_infOp hτ))
      rw [← hKξ, relKappa_limit hξlim (fun η hη => has_before_indexCut p (hη.trans hξcut))] at hmlt
      obtain ⟨⟨η, hηξ⟩, hmη⟩ := Ordinal.lt_iSup_iff.1 hmlt
      have hHη : HasRelKappa τ η := has_before_indexCut p (hηξ.trans hξcut)
      have hKlt : relKappa τ η < infOp τ :=
        hKξ ▸ relKappa_strictMono (has_before_indexCut p hξcut) hηξ
      exact ⟨relKappa τ η, hmη, hKlt, relKappa_min1 hHη⟩
  · intro h x hx
    rw [← iSup_relTowerID_eq_infOp τ] at hx
    obtain ⟨m, hxm⟩ := Ordinal.lt_iSup_iff.1 hx
    obtain ⟨L, hmL, hLinf, hminL⟩ := h m
    have hxL : x < L := hxm.trans hmL
    exact ⟨L, hxL, hLinf, fun hr => hminL x hxL hr⟩

/-- `chainCut τ ≤ infOp τ` holds iff every canonical relative chain wall `firstTop τ d` lies
strictly below `infOp τ`. -/
theorem chainCut_le_infOp_iff_forall_firstTop_lt {τ : O} (p : AddIndec τ) :
    chainCut τ ≤ infOp τ ↔ ∀ d : ℕ, firstTop τ d < infOp τ := by
  constructor
  · intro hle d
    exact (top_lt_cut p.pos d).trans_le hle
  · intro h
    exact Ordinal.iSup_le fun d => (h d).le

/-- **All-Base Relative `HEIGHT` (`RelC = RelW`) Collapse under the `relMuAt`–`muBase` Bridge:**
conditional on the two one-sided `relMuAt`–`muBase` inequalities of `HeightAllLevelTowerBridge`,
for **every** Wilken base `τ ∈ E₁`:
1. `indexCut τ p = infOp τ` and `infOp τ ≤ chainCut τ`,
2. `chainCut τ = infOp τ ↔ indexCut τ p = chainCut τ`,
3. `chainCut τ = infOp τ ↔ ∀ d : ℕ, firstTop τ d < infOp τ`,
4. `chainCut τ = infOp τ → RelStops τ (infOp τ)`. -/
theorem indexCut_eq_infOp_and_relCW_collapse_of_mu_bridge {R : Rows}
    (hR : presents (· ≤ 2) false R)
    (hUpper : ∀ τ, IsE1 τ → ∀ α, τ < α → α < infOp τ → IsEps α → relMuAt τ α ≤ muBase τ α)
    (hLower : ∀ τ, IsE1 τ → ∀ d : ℕ,
      muBase τ (relTowerID τ (d + 1)) ≤ relMuAt τ (relTowerID τ (d + 1)))
    {τ : O} (hτ : IsE1 τ) (p : AddIndec τ) :
    indexCut τ p = infOp τ ∧
      infOp τ ≤ chainCut τ ∧
      (chainCut τ = infOp τ ↔ indexCut τ p = chainCut τ) ∧
      (chainCut τ = infOp τ ↔ ∀ d : ℕ, firstTop τ d < infOp τ) ∧
      (chainCut τ = infOp τ → RelStops τ (infOp τ)) := by
  have hlev : ∀ d : ℕ, firstIndex τ p d = relTowerID τ d := fun d =>
    firstIndex_eq_relTowerID_of_mu_bridge hR hUpper hLower d τ hτ p
  have hcut : indexCut τ p = infOp τ := by
    rw [indexCut, ← iSup_relTowerID_eq_infOp τ]
    exact iSup_congr hlev
  have hle : infOp τ ≤ chainCut τ := hcut ▸ indexCut_le_chainCut p
  have hiff1 : chainCut τ = infOp τ ↔ indexCut τ p = chainCut τ := by
    rw [hcut, eq_comm]
  have hiff2 : chainCut τ = infOp τ ↔ ∀ d : ℕ, firstTop τ d < infOp τ := by
    rw [← chainCut_le_infOp_iff_forall_firstTop_lt p]
    exact ⟨fun heq => heq.le, fun h => le_antisymm h hle⟩
  have hst : chainCut τ = infOp τ → RelStops τ (infOp τ) := fun heq =>
    heq ▸ (relStops_chainCut p).2.2
  exact ⟨hcut, hle, hiff1, hiff2, hst⟩

end RelativeHeightBridge

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private abbrev NFNote := {x : ONote // x.NF}

private def nTwo : NFNote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NFNote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nFour : NFNote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nOmegaSqMulTwo : NFNote := ⟨.oadd nTwo.val 2 .zero, by decide⟩
private def nOmegaCube : NFNote := ⟨.oadd nThree.val 1 .zero, by decide⟩
private def nOmegaPowOmegaSqMulTwo : NFNote := ⟨.oadd nOmegaSqMulTwo.val 1 .zero, by decide⟩
private def nOmegaPowOmegaCube : NFNote := ⟨.oadd nOmegaCube.val 1 .zero, by decide⟩

/-- Verified `< ε₀` endpoint: `endpoint (ω^(ω² * 2)) = ω^(ω² * 2) + ω² * 2 + 2`. -/
theorem r1calc_omegaPow_omegaSq_mul_two_endpoint :
    endpoint nOmegaPowOmegaSqMulTwo.val =
      .oadd nOmegaSqMulTwo.val 1 (.oadd nTwo.val 2 nTwo.val) := by
  decide

/-- Verified `< ε₀` interval check at `ω^(ω² * 2)` (true at endpoint, false one step past). -/
theorem r1calc_omegaPow_omegaSq_mul_two_interval :
    intervalCheck nOmegaPowOmegaSqMulTwo
      ⟨.oadd nOmegaSqMulTwo.val 1 (.oadd nTwo.val 2 nTwo.val), by decide⟩ = true ∧
    intervalCheck nOmegaPowOmegaSqMulTwo
      ⟨.oadd nOmegaSqMulTwo.val 1 (.oadd nTwo.val 2 nThree.val), by decide⟩ = false := by
  decide

/-- Verified `< ε₀` endpoint: `endpoint (ω^(ω³)) = ω^(ω³) + ω³ + 3`. -/
theorem r1calc_omegaPow_omegaCube_endpoint :
    endpoint nOmegaPowOmegaCube.val =
      .oadd nOmegaCube.val 1 (.oadd nThree.val 1 nThree.val) := by
  decide

/-- Verified `< ε₀` interval check at `ω^(ω³)` (true at endpoint, false one step past). -/
theorem r1calc_omegaPow_omegaCube_interval :
    intervalCheck nOmegaPowOmegaCube
      ⟨.oadd nOmegaCube.val 1 (.oadd nThree.val 1 nThree.val), by decide⟩ = true ∧
    intervalCheck nOmegaPowOmegaCube
      ⟨.oadd nOmegaCube.val 1 (.oadd nThree.val 1 nFour.val), by decide⟩ = false := by
  decide

end R1CalculatorChecks

#print axioms relStops_chainCut
#print axioms exists_unique_relKappa_eq_of_min1_lt_chainCut
#print axioms relKappa_isSuccLimit_iff_lt_indexCut
#print axioms relStops_le_chainCut_iff
#print axioms relStops_iff_min1_of_isSuccLimit_le_chainCut
#print axioms relStops_pos_lt_chainCut_iff_omega_mul
#print axioms relLh_firstRoot_eq_firstTop
#print axioms firstRoot_lt_firstTop_and_not_relStops_firstTop
#print axioms firstRoot_stops_spec
#print axioms firstRoot_strictMono
#print axioms iSup_firstRoot_eq_chainCut
#print axioms relNextEpsRoot_stops_spec
#print axioms nextEpsLimit_le_firstIndex_succ
#print axioms nextEpsLimit_lt_indexCut
#print axioms nextEpsLimit_iterate_lt_indexCut
#print axioms relStops_one_iff_stops_of_le_coreBound
#print axioms stops_iff_le_coreBound_and_relStops_one
#print axioms relStops_one_coreBound
#print axioms relStops_relTowerID_zero
#print axioms relStops_infOp_of_cofinal_relStops
#print axioms relStops_infOp_iff_forall_m_exists_min1_gt_relTowerID_of_le_chainCut
#print axioms chainCut_le_infOp_iff_forall_firstTop_lt
#print axioms indexCut_eq_infOp_and_relCW_collapse_of_mu_bridge
#print axioms r1calc_omegaPow_omegaSq_mul_two_endpoint
#print axioms r1calc_omegaPow_omegaSq_mul_two_interval
#print axioms r1calc_omegaPow_omegaCube_endpoint
#print axioms r1calc_omegaPow_omegaCube_interval

end LogicUnity.CrossRepo.HeightRelStopsChainCut
