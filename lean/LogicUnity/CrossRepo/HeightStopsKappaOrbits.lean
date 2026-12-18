import LogicUnity.CrossRepo.HeightStopsTerminalCaps
import LogicUnity.CrossRepo.HeightStopsUniformLower
import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.RnAnswerCoreReduction
import R1Calculator

/-!
# HEIGHT (`Stops`): `κ`-Orbit & Epsilon-`lh` Orbit Dichotomies, `FixKappa` CLUB / 6-Way
`A = C` TFAE, Exact `Stops R A` Characterization, and Wilken-Tower Orbit `Stops` Criteria

Advances `ROADMAP.md` Queue 1 (`HEIGHT`, `C = W`, **Stops** priority) against repo HEAD `d9c248f`:

1. **Unconditional `nextEps` closure of `A` and CLUB-closure of `FixKappa` / `EpsFixKappa`:**
   - `nativeChainIndex_isEps`: every `nativeChainIndex n` is an epsilon number.
   - `nextEps_lt_A`: for every `α < A`, `nextEps α < A`.
   - `fixKappa_iSup_of_lt_A` & `epsFixKappa_iSup_of_lt_A`: arbitrary nonempty suprema `< A`
     of `κ`-fixed points (resp. epsilon `κ`-fixed points) remain `κ`-fixed (resp. epsilon
     `κ`-fixed and `TerminalCapClosed`), yielding `OpenWall R`, `Min1 (R 1)`, and `Stops R`
     at every limit supremum.

2. **Unconditional `kappaOrbit`, `lhOrbit`, and `epsLhOrbit` trichotomies for every `α < A`:**
   - `kappaOrbit R α`: clamped iteration of `kappaVal R` starting at `α`.
   - `lhOrbit α`: clamped iteration of `x ↦ lhVal x + 1` starting at `α`.
   - `epsLhOrbit α`: clamped iteration of `x ↦ nextEps (lhVal x)` starting at `nextEps α`.
   - `kappaOrbit_trichotomy`, `lhOrbit_trichotomy`, `epsLhOrbit_trichotomy`: exact 3-way
     classification of the orbit supremum (bounded exact least fixed point `< A`; cofinal in `A`
     forcing `A = coreBound`; or escape past `A` forcing `A < coreBound`).
   - `lhOrbit_iSup_stops` & `epsLhOrbit_iSup_stops`: unconditionally for every `α < A`,
     `⨆ n, lhOrbit α n` (resp. `⨆ n, epsLhOrbit α n`) is a limit (resp. epsilon) ordinal strictly
     above `α` and `≤ coreBound` satisfying `Stops R`, `OpenWall R`, and `Min1 (R 1)`.
   - `alpha1Plus_orbit_stops`: unconditional instantiation at `α₁⁺ = nextEps (nativeChainIndex 1)`
     (the least non-`κ`-fixed epsilon), producing unconditional `Stops` / `OpenWall` / `Min1`
     orbit limits strictly above `α₁⁺` (and strictly above `chainValue 3` for `epsLhOrbit`).

3. **6-way `A = C` TFAE, CLUB characterization, and exact `Stops R A` dichotomy:**
   - `answer_eq_coreBound_tfae_orbits`: upgrades `RnAnswerCoreReduction.answer_eq_coreBound_of_fixed_cofinal`
     to a full 6-way equivalence (including cofinality of `FixKappa`, `EpsFixKappa`,
     `TerminalCapClosed` epsilons, and boundedness of `kappaOrbit` and `epsLhOrbit` below `A`).
   - `stops_canonicalAnswer_iff`: exact characterization
     `Stops R A ↔ A = coreBound ∨ ∃ α < A, (ω : O) ^ α = α ∧ kappaVal R α = A ∧ A ≤ lhVal α`.

4. **Exact Wilken-tower (`W = oneInf stdΩ`) orbit-boundedness `Stops` & `TerminalCapClosed` equivalences:**
   - `oneInf_terminalCapClosed_tfae`: for `oneInf stdΩ ≤ A`, exact 4-way equivalence between
     `TerminalCapClosed R (oneInf stdΩ)`, `epsLhOrbit` boundedness below `oneInf stdΩ` from every
     finite level `towerID n`, cofinal `EpsFixKappa` below `oneInf stdΩ`, and cofinal
     `TerminalCapClosed` epsilons below `oneInf stdΩ` — all implying `Stops R (oneInf stdΩ)`
     and `oneInf stdΩ ≤ coreBound`.
   - `stops_oneInf_of_tower_lhOrbit_bounded`: same for `lhOrbit (towerID n)`.

5. **`R1Calculator` kernel checks (`by decide`) below `ε₀`** illustrating pure-`R₁` `endpoint + 1`
   orbit steps.
-/

namespace LogicUnity.CrossRepo.HeightStopsKappaOrbits

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
  (towerID nativeChainIndex towerID_eq_thetaSup iSup_towerID towerID_lt_W
   nativeChainIndex_lt_A iSup_nativeChainIndex nativeChain_at_canonical_top
   normalized_chain_component nativeChainFirst nativeChainLast nativeChainFirst_le)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit stops_iff_openWall_of_isSuccLimit
   coreBound_isSuccLimit oneInf_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   lhVal_lt_of_terminalCapClosed lhVal_closed_iff_terminalCapClosed
   kappaVal_eq_self_iff_terminalCapClosed stops_and_walls_of_terminalCapClosed_le
   oneInf_isEps stops_oneInf_of_terminalCapClosed)
open LogicUnity.CrossRepo.HeightWitnessSplit (stops_of_cofinal_openWall)
open LogicUnity.CrossRepo.NativeMuFirstLevel
  (nativeChainIndex_one_data chainValue_three)
open LogicUnity.CrossRepo.RnAnswerCoreReduction
  (answer_add_lt answer_le_coreBound answer_eq_coreBound_iff_lhVal
   answer_eq_coreBound_iff_kappaVal obstruction kappaVal_eq_self_iff)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_min1_of)
open LogicUnity.CrossRepo.RnCarlsonRecurrence
  (canonicalAnswer_two_epsilon isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue chainCanon)
open LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure (le_lhVal)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 laws root root_le_of)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_spec kappaVal_strictMono lhVal_strictMono
   le_kappaVal kappaVal_le_lhVal kappaVal_lt_coreBound lhVal_lt_coreBound
   kappaVal_limit lhVal_lt_kappaVal_of_lt lhVal_valueIndex iSup_kappaVal_eq_coreBound)
open LogicUnity.CrossRepo.RnSerialCalibration (rows2_rows1)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)

/-! ### 1. Unconditional `nextEps` closure of `A` and CLUB-closure of `FixKappa` / `EpsFixKappa` -/

section NextEpsAndClub

/-- Every canonical chain index `nativeChainIndex n` is an epsilon ordinal. -/
theorem nativeChainIndex_isEps (n : ℕ) :
    (ω : O) ^ nativeChainIndex n = nativeChainIndex n := by
  have hR : presents (· ≤ 2) false RnWilken313.rows := RnWilken313.presents_rows
  obtain ⟨f, hF, htop⟩ := nativeChain_at_canonical_top hR n
  have hα : nativeChainIndex n < A := nativeChainIndex_lt_A n
  have hlh : lhVal (nativeChainIndex n) = chainValue (n + 2) :=
    lhVal_valueIndex (chainCanon (N := n + 2) (by omega))
  have hL : f nativeChainLast ≤ lhVal (nativeChainIndex n) := by
    rw [htop, hlh]
  have hK : kappaVal RnWilken313.rows (nativeChainIndex n) ≤ f nativeChainFirst := by
    have hr1 : RnWilken313.rows 1 (f nativeChainFirst) (f nativeChainLast) :=
      rows2_rows1 hR (hF.2 nativeChainFirst nativeChainLast (nativeChainFirst_le _))
    have hroot_le : root (RnWilken313.rows 1) (f nativeChainLast) ≤ f nativeChainFirst :=
      root_le_of hr1
    have hκ_eq : kappaVal RnWilken313.rows (nativeChainIndex n) =
        root (RnWilken313.rows 1) (f nativeChainLast) := by
      have hspec := kappaVal_spec hR hα
      have hmem : RnWilken313.rows 1 (kappaVal RnWilken313.rows (nativeChainIndex n))
          (f nativeChainLast) := by
        rw [htop, ← hlh]; exact hspec.2.1.1
      have hle1 : root (RnWilken313.rows 1) (f nativeChainLast) ≤
          kappaVal RnWilken313.rows (nativeChainIndex n) := root_le_of hmem
      have hle2 : kappaVal RnWilken313.rows (nativeChainIndex n) ≤
          root (RnWilken313.rows 1) (f nativeChainLast) := by
        by_contra hgt
        have hlt := not_le.1 hgt
        have hrm := RnKappaIndex.root_mem (laws hR) (f nativeChainLast)
        have hle_last : kappaVal RnWilken313.rows (nativeChainIndex n) ≤ f nativeChainLast :=
          (laws hR).le hmem
        exact hspec.1 _ hlt ((laws hR).between hrm hlt.le hle_last)
      exact le_antisymm hle2 hle1
    exact hκ_eq.trans_le hroot_le
  exact (normalized_chain_component hR hF htop hα hK hL).1

/-- Unconditionally, `A = canonicalAnswer 2` is closed under `nextEps`. -/
theorem nextEps_lt_A {α : O} (hα : α < A) : nextEps α < A := by
  have hlt : α < ⨆ n : ℕ, nativeChainIndex n := by rwa [iSup_nativeChainIndex]
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hlt
  exact (nextEps_le_of_lt_eps hn (nativeChainIndex_isEps n)).trans_lt (nativeChainIndex_lt_A n)

/-- `A = canonicalAnswer 2` is a limit ordinal. -/
theorem answer_isSuccLimit : IsSuccLimit A := by
  have hpos : (0 : O) < A := by
    change (0 : O) < Proofs.N61.canonicalAnswer 2
    rw [← canonicalAnswer_two_epsilon]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  change IsSuccLimit (Proofs.N61.canonicalAnswer 2)
  have h := isSuccLimit_omega0_opow hpos
  rwa [canonicalAnswer_two_epsilon] at h

/-- The set of native `κ`-fixed points strictly below `A`. -/
def FixKappa (R : Rows) (β : O) : Prop :=
  β < A ∧ kappaVal R β = β

/-- The set of native epsilon `κ`-fixed points strictly below `A`. -/
def EpsFixKappa (R : Rows) (β : O) : Prop :=
  β < A ∧ (ω : O) ^ β = β ∧ kappaVal R β = β

theorem epsFixKappa_imp_fixKappa {R : Rows} {β : O} (h : EpsFixKappa R β) :
    FixKappa R β := ⟨h.1, h.2.2⟩

theorem epsFixKappa_iff_terminalCapClosed {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ : β < A) (ep : (ω : O) ^ β = β) :
    EpsFixKappa R β ↔ TerminalCapClosed R β := by
  simp only [EpsFixKappa, hβ, ep, true_and]
  exact kappaVal_eq_self_iff_terminalCapClosed hR hβ ep

/-- Every `FixKappa R β` is a native `OpenWall` and `Min1`, and if it is a limit ordinal,
also satisfies `Stops R β`. -/
theorem fixKappa_spec {R : Rows} (hR : presents (· ≤ 2) false R) {β : O} (h : FixKappa R β) :
    OpenWall R β ∧ Min1 (R 1) β ∧ β < coreBound ∧ (IsSuccLimit β → Stops R β) := by
  have hmin : Min1 (R 1) β := h.2 ▸ (kappaVal_spec hR h.1).1
  have hopen : OpenWall R β := (min1_iff_openWall hR β).1 hmin
  have hlt : β < coreBound := h.2 ▸ kappaVal_lt_coreBound hR h.1
  exact ⟨hopen, hmin, hlt, fun hlim => (stops_iff_min1_of_isSuccLimit hR hlim).2 hmin⟩

/-- **Supremum closure of `FixKappa R` below `A`:** for any nonempty small family of
`κ`-fixed points whose supremum `L` lies `< A`, `L` is again a `κ`-fixed point (and
satisfies `OpenWall R L`, `Min1 (R 1) L`, and `Stops R L` if `L` is a limit). -/
theorem fixKappa_iSup_of_lt_A {R : Rows} (hR : presents (· ≤ 2) false R)
    {ι : Type*} [Small.{0} ι] [Nonempty ι] {f : ι → O}
    (hf : ∀ i, FixKappa R (f i)) (hL : (⨆ i, f i) < A) :
    FixKappa R (⨆ i, f i) := by
  refine ⟨hL, ?_⟩
  by_cases hex : ∃ i, f i = ⨆ j, f j
  · obtain ⟨i, hi⟩ := hex
    rw [← hi]; exact (hf i).2
  · push Not at hex
    have hlt_i : ∀ i, f i < ⨆ j, f j := fun i =>
      (Ordinal.le_iSup f i).lt_of_ne (hex i)
    have hlim : IsSuccLimit (⨆ i, f i) := by
      have hpos : (0 : O) < ⨆ i, f i :=
        lt_of_le_of_lt zero_le (hlt_i (Classical.arbitrary ι))
      refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
      intro a ha
      obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 ha.lt
      exact ha.2 hi (hlt_i i)
    rw [kappaVal_limit hR hlim hL]
    refine le_antisymm ?_ ?_
    · refine Ordinal.iSup_le fun x => ?_
      obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 x.2
      have hmono : kappaVal R x.1 ≤ kappaVal R (f i) :=
        (kappaVal_strictMono hR hi (hf i).1).le
      rw [(hf i).2] at hmono
      exact hmono.trans (Ordinal.le_iSup f i)
    · refine Ordinal.iSup_le fun i => ?_
      have hfi := hlt_i i
      calc f i = kappaVal R (f i) := (hf i).2.symm
        _ ≤ ⨆ x : Set.Iio (⨆ j, f j), kappaVal R x.1 :=
            Ordinal.le_iSup (fun x : Set.Iio (⨆ j, f j) => kappaVal R x.1) ⟨f i, hfi⟩

/-- Helper: any nonempty supremum of epsilon ordinals is an epsilon ordinal. -/
theorem isEps_iSup {ι : Type*} [Small.{0} ι] [Nonempty ι] {f : ι → O}
    (hep : ∀ i, (ω : O) ^ f i = f i) :
    (ω : O) ^ (⨆ i, f i) = ⨆ i, f i := by
  refine le_antisymm ?_ (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  by_cases hex : ∃ i, f i = ⨆ j, f j
  · obtain ⟨i, hi⟩ := hex
    rw [← hi, hep i]
  · push Not at hex
    have hlt_i : ∀ i, f i < ⨆ j, f j := fun i =>
      (Ordinal.le_iSup f i).lt_of_ne (hex i)
    have hlim : IsSuccLimit (⨆ i, f i) := by
      have hpos : (0 : O) < ⨆ i, f i :=
        lt_of_le_of_lt zero_le (hlt_i (Classical.arbitrary ι))
      refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
      intro a ha
      obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 ha.lt
      exact ha.2 hi (hlt_i i)
    exact (Order.isNormal_iff.1 (Ordinal.isNormal_opow Ordinal.one_lt_omega0)).2 _ hlim _
      fun a ha => by
        obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 ha
        exact (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hi).le.trans_eq
          (hep i)).trans (Ordinal.le_iSup f i)

/-- **Supremum closure of `EpsFixKappa R` below `A`:** any nonempty small supremum `< A`
of epsilon `κ`-fixed points is again an epsilon `κ`-fixed point, `TerminalCapClosed R`,
`OpenWall R`, `Min1 (R 1)`, and `Stops R`. -/
theorem epsFixKappa_iSup_of_lt_A {R : Rows} (hR : presents (· ≤ 2) false R)
    {ι : Type*} [Small.{0} ι] [Nonempty ι] {f : ι → O}
    (hf : ∀ i, EpsFixKappa R (f i)) (hL : (⨆ i, f i) < A) :
    EpsFixKappa R (⨆ i, f i) ∧ TerminalCapClosed R (⨆ i, f i) ∧
      OpenWall R (⨆ i, f i) ∧ Min1 (R 1) (⨆ i, f i) ∧ Stops R (⨆ i, f i) := by
  have hfix := fixKappa_iSup_of_lt_A hR (fun i => epsFixKappa_imp_fixKappa (hf i)) hL
  have hep := isEps_iSup (fun i => (hf i).2.1)
  have hcap := (kappaVal_eq_self_iff_terminalCapClosed hR hL hep).1 hfix.2
  have hpos : (0 : O) < ⨆ i, f i := by
    rw [← hep]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
  have hlim : IsSuccLimit (⨆ i, f i) := hep ▸ isSuccLimit_omega0_opow hpos
  have hspec := fixKappa_spec hR hfix
  exact ⟨⟨hL, hep, hfix.2⟩, hcap, hspec.1, hspec.2.1, hspec.2.2.2 hlim⟩

end NextEpsAndClub

/-! ### 2. Unconditional `kappaOrbit`, `lhOrbit`, and `epsLhOrbit` trichotomies -/

section Orbits

/-- Clamped `κ`-orbit starting at `α`: iterates `kappaVal R` while `< A`, clamping to `coreBound`. -/
noncomputable def kappaOrbit (R : Rows) (α : O) : ℕ → O
  | 0 => α
  | n + 1 => if kappaOrbit R α n < A then kappaVal R (kappaOrbit R α n) else coreBound

/-- Clamped `lh`-orbit starting at `α`: iterates `x ↦ lhVal x + 1` while `< A`, clamping to `coreBound`. -/
noncomputable def lhOrbit (α : O) : ℕ → O
  | 0 => α
  | n + 1 => if lhOrbit α n < A then lhVal (lhOrbit α n) + 1 else coreBound

/-- Clamped epsilon-`lh` orbit starting at `nextEps α`: iterates `x ↦ nextEps (lhVal x)` while
both `x < A` and `lhVal x < A`, clamping to `coreBound` otherwise. -/
noncomputable def epsLhOrbit (α : O) : ℕ → O
  | 0 => nextEps α
  | n + 1 =>
      if epsLhOrbit α n < A ∧ lhVal (epsLhOrbit α n) < A then
        nextEps (lhVal (epsLhOrbit α n))
      else coreBound

theorem kappaOrbit_le_coreBound {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < A) : ∀ n, kappaOrbit R α n ≤ coreBound
  | 0 => hα.le.trans answer_le_coreBound
  | n + 1 => by
    simp only [kappaOrbit]
    split_ifs with h
    · exact (kappaVal_lt_coreBound hR h).le
    · exact le_rfl

theorem kappaOrbit_mono {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < A) : Monotone (kappaOrbit R α) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [kappaOrbit]
  split_ifs with h
  · exact le_kappaVal hR h
  · exact kappaOrbit_le_coreBound hR hα n

theorem lhOrbit_le_coreBound {α : O} (hα : α < A) : ∀ n, lhOrbit α n ≤ coreBound
  | 0 => hα.le.trans answer_le_coreBound
  | n + 1 => by
    simp only [lhOrbit]
    split_ifs with h
    · exact (RnUnmarkedCore313.add_one_lt_coreBound (lhVal_lt_coreBound h)).le
    · exact le_rfl

theorem lhOrbit_mono {α : O} (hα : α < A) : Monotone (lhOrbit α) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [lhOrbit]
  split_ifs with h
  · exact (le_lhVal h).trans (lt_add_one _).le
  · exact lhOrbit_le_coreBound hα n

theorem lhOrbit_lt_succ_of_lt_A {α : O} {n : ℕ} (h : lhOrbit α n < A) :
    lhOrbit α n < lhOrbit α (n + 1) := by
  simp only [lhOrbit, if_pos h]
  exact (le_lhVal h).trans_lt (lt_add_one _)

theorem epsLhOrbit_le_coreBound {α : O} (hα : α < A) : ∀ n, epsLhOrbit α n ≤ coreBound
  | 0 => (nextEps_lt_A hα).le.trans answer_le_coreBound
  | n + 1 => by
    simp only [epsLhOrbit]
    split_ifs with h
    · exact (nextEps_lt_A h.2).le.trans answer_le_coreBound
    · exact le_rfl

theorem epsLhOrbit_mono {α : O} (hα : α < A) : Monotone (epsLhOrbit α) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [epsLhOrbit]
  split_ifs with h
  · exact (le_lhVal h.1).trans (lt_nextEps _).le
  · exact epsLhOrbit_le_coreBound hα n

theorem epsLhOrbit_lt_succ_of_lt_A {α : O} {n : ℕ}
    (h : epsLhOrbit α n < A ∧ lhVal (epsLhOrbit α n) < A) :
    epsLhOrbit α n < epsLhOrbit α (n + 1) := by
  simp only [epsLhOrbit, if_pos h]
  exact (le_lhVal h.1).trans_lt (lt_nextEps _)

/-- Unconditional `Stops` / `OpenWall` / `Min1` at `coreBound`. -/
theorem stops_coreBound {R : Rows} (hR : presents (· ≤ 2) false R) :
    Stops R coreBound ∧ OpenWall R coreBound ∧ Min1 (R 1) coreBound := by
  have hmin : Min1 (R 1) coreBound := coreBound_min1_of hR
  exact ⟨(stops_iff_min1_of_isSuccLimit hR coreBound_isSuccLimit).2 hmin,
         (min1_iff_openWall hR coreBound).1 hmin, hmin⟩

/-- **Exact `kappaOrbit` trichotomy:** for every `α < A`, letting `L := ⨆ n, kappaOrbit R α n`,
either:
1. `L < A`, and `L` is the exact least `κ`-fixed point `≥ α` (with `OpenWall`, `Min1`);
2. `L = A`, which forces `A = coreBound` and `Stops R A`; or
3. `L = coreBound`, which forces `A < coreBound` and produces an explicit escape step `n` with
   `kappaOrbit R α n < A ≤ kappaVal R (kappaOrbit R α n)`. -/
theorem kappaOrbit_trichotomy {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < A) :
    let L := ⨆ n : ℕ, kappaOrbit R α n
    (L < A ∧ IsLeast {β : O | α ≤ β ∧ FixKappa R β} L ∧ OpenWall R L ∧ Min1 (R 1) L) ∨
    (L = A ∧ A = coreBound ∧ Stops R A) ∨
    (L = coreBound ∧ A < coreBound ∧
      ∃ n : ℕ, kappaOrbit R α n < A ∧ A ≤ kappaVal R (kappaOrbit R α n)) := by
  intro L
  have hmono := kappaOrbit_mono hR hα
  by_cases hall : ∀ n : ℕ, kappaOrbit R α n < A
  · have hLA : L ≤ A := Ordinal.iSup_le fun n => (hall n).le
    rcases hLA.lt_or_eq with hlt | heq
    · refine Or.inl ⟨hlt, ?_, ?_⟩
      · have hαL : α ≤ L := Ordinal.le_iSup (kappaOrbit R α) 0
        have hfix : FixKappa R L := by
          refine ⟨hlt, ?_⟩
          by_cases hst : ∃ n : ℕ, kappaOrbit R α n = L
          · obtain ⟨n, hn⟩ := hst
            have hstep : kappaOrbit R α (n + 1) = kappaVal R (kappaOrbit R α n) := by
              simp only [kappaOrbit, if_pos (hall n)]
            have hle : kappaVal R L ≤ L := by
              calc kappaVal R L = kappaOrbit R α (n + 1) := by rw [← hn, hstep]
                _ ≤ L := Ordinal.le_iSup (kappaOrbit R α) (n + 1)
            exact le_antisymm hle (le_kappaVal hR hlt)
          · push Not at hst
            have hlt_n : ∀ n, kappaOrbit R α n < L := fun n =>
              (Ordinal.le_iSup (kappaOrbit R α) n).lt_of_ne (hst n)
            have hlim : IsSuccLimit L := by
              have hpos : (0 : O) < L := lt_of_le_of_lt zero_le (hlt_n 0)
              refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
              intro a ha
              obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 ha.lt
              exact ha.2 hn (hlt_n n)
            rw [kappaVal_limit hR hlim hlt]
            refine le_antisymm ?_ (Ordinal.iSup_le fun n => ?_)
            · refine Ordinal.iSup_le fun x => ?_
              obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 x.2
              have hstep : kappaOrbit R α (n + 1) = kappaVal R (kappaOrbit R α n) := by
                simp only [kappaOrbit, if_pos (hall n)]
              exact ((kappaVal_strictMono hR hn (hall n)).le.trans_eq hstep.symm).trans
                (Ordinal.le_iSup (kappaOrbit R α) (n + 1))
            · exact (le_kappaVal hR (hall n)).trans
                (Ordinal.le_iSup (fun x : Set.Iio L => kappaVal R x.1) ⟨kappaOrbit R α n, hlt_n n⟩)
        refine ⟨⟨hαL, hfix⟩, ?_⟩
        rintro β ⟨hαβ, hβA, hβfix⟩
        refine Ordinal.iSup_le fun n => ?_
        induction n with
        | zero => exact hαβ
        | succ n ih =>
          simp only [kappaOrbit, if_pos (hall n)]
          rcases ih.lt_or_eq with hlt' | heq'
          · exact (kappaVal_strictMono hR hlt' hβA).le.trans_eq hβfix
          · rw [heq', hβfix]
      · have hspec := fixKappa_spec hR (by
          -- reuse fixity directly
          have hαL : α ≤ L := Ordinal.le_iSup (kappaOrbit R α) 0
          by_cases hst : ∃ n : ℕ, kappaOrbit R α n = L
          · obtain ⟨n, hn⟩ := hst
            have hstep : kappaOrbit R α (n + 1) = kappaVal R (kappaOrbit R α n) := by
              simp only [kappaOrbit, if_pos (hall n)]
            exact ⟨hlt, le_antisymm
              (calc kappaVal R L = kappaOrbit R α (n + 1) := by rw [← hn, hstep]
                _ ≤ L := Ordinal.le_iSup (kappaOrbit R α) (n + 1))
              (le_kappaVal hR hlt)⟩
          · push Not at hst
            have hlt_n : ∀ n, kappaOrbit R α n < L := fun n =>
              (Ordinal.le_iSup (kappaOrbit R α) n).lt_of_ne (hst n)
            have hlim : IsSuccLimit L := by
              have hpos : (0 : O) < L := lt_of_le_of_lt zero_le (hlt_n 0)
              refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
              intro a ha
              obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 ha.lt
              exact ha.2 hn (hlt_n n)
            refine ⟨hlt, ?_⟩
            rw [kappaVal_limit hR hlim hlt]
            refine le_antisymm (Ordinal.iSup_le fun x => ?_) (Ordinal.iSup_le fun n => ?_)
            · obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 x.2
              have hstep : kappaOrbit R α (n + 1) = kappaVal R (kappaOrbit R α n) := by
                simp only [kappaOrbit, if_pos (hall n)]
              exact ((kappaVal_strictMono hR hn (hall n)).le.trans_eq hstep.symm).trans
                (Ordinal.le_iSup (kappaOrbit R α) (n + 1))
            · exact (le_kappaVal hR (hall n)).trans
                (Ordinal.le_iSup (fun x : Set.Iio L => kappaVal R x.1) ⟨kappaOrbit R α n, hlt_n n⟩))
        exact ⟨hspec.1, hspec.2.1⟩
    · have hAC : A = coreBound := by
        refine (answer_eq_coreBound_iff_kappaVal hR).2 fun ξ hξ => ?_
        have hξ' : ξ < L := heq.symm ▸ hξ
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hξ'
        have hstep : kappaOrbit R α (n + 1) = kappaVal R (kappaOrbit R α n) := by
          simp only [kappaOrbit, if_pos (hall n)]
        exact (kappaVal_strictMono hR hn (hall n)).trans
          (hstep.symm.trans_lt (hall (n + 1)))
      have hSA : Stops R A := hAC ▸ (stops_coreBound hR).1
      exact Or.inr (Or.inl ⟨heq, hAC, hSA⟩)
  · push Not at hall
    let n₀ := Nat.find hall
    have hn₀_ge : A ≤ kappaOrbit R α n₀ := Nat.find_spec hall
    have hn₀_pos : 0 < n₀ := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | hp
      · exfalso; rw [h0] at hn₀_ge; exact hα.not_ge hn₀_ge
      · exact hp
    let m := n₀ - 1
    have hm_succ : m + 1 = n₀ := Nat.sub_add_cancel hn₀_pos
    have hm_lt : kappaOrbit R α m < A := not_le.1 (Nat.find_min hall (by omega))
    have hstep : kappaOrbit R α n₀ = kappaVal R (kappaOrbit R α m) := by
      rw [← hm_succ]; simp only [kappaOrbit, if_pos hm_lt]
    have hge_k : A ≤ kappaVal R (kappaOrbit R α m) := hstep ▸ hn₀_ge
    have hAC_lt : A < coreBound := hge_k.trans_lt (kappaVal_lt_coreBound hR hm_lt)
    have hnext_cb : kappaOrbit R α (n₀ + 1) = coreBound := by
      simp only [kappaOrbit, if_neg (not_lt.2 hn₀_ge)]
    have hL_cb : L = coreBound :=
      le_antisymm (Ordinal.iSup_le (kappaOrbit_le_coreBound hR hα))
        (hnext_cb ▸ Ordinal.le_iSup (kappaOrbit R α) (n₀ + 1))
    exact Or.inr (Or.inr ⟨hL_cb, hAC_lt, m, hm_lt, hge_k⟩)

/-- **Exact `lhOrbit` trichotomy:** for every `α < A`, letting `L := ⨆ n, lhOrbit α n`,
`L` is always a limit ordinal strictly above `α` (`≤ coreBound`) satisfying `Stops R L`,
`OpenWall R L`, and `Min1 (R 1) L`, and satisfies the exact 3-way classification:
1. `L < A`: `L` is the least limit `κ`-fixed point strictly above `α`;
2. `L = A`: forces `A = coreBound` and `Stops R A`;
3. `L = coreBound`: forces `A < coreBound` with explicit witness `lhOrbit α n < A ≤ lhVal (lhOrbit α n)`. -/
theorem lhOrbit_trichotomy {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < A) :
    let L := ⨆ n : ℕ, lhOrbit α n
    (L < A ∧ α < L ∧ IsSuccLimit L ∧
      IsLeast {β : O | α < β ∧ IsSuccLimit β ∧ FixKappa R β} L ∧
      Stops R L ∧ OpenWall R L ∧ Min1 (R 1) L) ∨
    (L = A ∧ A = coreBound ∧ Stops R A) ∨
    (L = coreBound ∧ A < coreBound ∧
      ∃ n : ℕ, lhOrbit α n < A ∧ A ≤ lhVal (lhOrbit α n)) := by
  intro L
  by_cases hall : ∀ n : ℕ, lhOrbit α n < A
  · have hstrict : StrictMono (lhOrbit α) :=
      strictMono_nat_of_lt_succ fun n => lhOrbit_lt_succ_of_lt_A (hall n)
    have hαL : α < L :=
      (hstrict (Nat.zero_lt_one)).trans_le (Ordinal.le_iSup (lhOrbit α) 1)
    have hlt_n : ∀ n, lhOrbit α n < L := fun n =>
      (hstrict (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup (lhOrbit α) (n + 1))
    have hlim : IsSuccLimit L := by
      have hpos : (0 : O) < L := lt_of_le_of_lt zero_le hαL
      refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
      intro a ha
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 ha.lt
      exact ha.2 hn (hlt_n n)
    have hLA : L ≤ A := Ordinal.iSup_le fun n => (hall n).le
    rcases hLA.lt_or_eq with hlt | heq
    · have hclosed : ∀ x < L, lhVal x < L := by
        intro x hx
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
        have hstep : lhOrbit α (n + 1) = lhVal (lhOrbit α n) + 1 := by
          simp only [lhOrbit, if_pos (hall n)]
        have hlh_le : lhVal x ≤ lhVal (lhOrbit α n) :=
          (lhVal_strictMono hn (hall n)).le
        exact (hlh_le.trans_lt (lt_add_one _)).trans (hstep.symm.trans_lt (hlt_n (n + 1)))
      have hfix : FixKappa R L :=
        ⟨hlt, (kappaVal_eq_self_iff hR hlim hlt).2 hclosed⟩
      have hspec := fixKappa_spec hR hfix
      refine Or.inl ⟨hlt, hαL, hlim, ⟨⟨hαL, hlim, hfix⟩, ?_⟩,
        hspec.2.2.2 hlim, hspec.1, hspec.2.1⟩
      rintro β ⟨hαβ, hβlim, hβA, hβfix⟩
      have hβcl := (kappaVal_eq_self_iff hR hβlim hβA).1 hβfix
      refine Ordinal.iSup_le fun n => ?_
      induction n with
      | zero => exact hαβ.le
      | succ n ih =>
        have hlt_prev : lhOrbit α n < β := by
          rcases n with _ | k
          · exact hαβ
          · -- `lhOrbit α (k + 1)` is a successor ordinal `≤ β`, while `β` is a limit ordinal
            have hstep : lhOrbit α (k + 1) = lhVal (lhOrbit α k) + 1 := by
              simp only [lhOrbit, if_pos (hall k)]
            refine ih.lt_of_ne fun heq' => ?_
            have hlt_k : lhVal (lhOrbit α k) < β := by
              rw [← heq', hstep]; exact lt_add_one _
            have hsucc_lt : lhVal (lhOrbit α k) + 1 < β := by
              simpa [Order.succ_eq_add_one] using hβlim.succ_lt hlt_k
            exact hsucc_lt.ne (hstep.symm.trans heq')
        simp only [lhOrbit, if_pos (hall n)]
        have hlt_lh := hβcl _ hlt_prev
        have hsucc_lt : lhVal (lhOrbit α n) + 1 < β := by
          simpa [Order.succ_eq_add_one] using hβlim.succ_lt hlt_lh
        exact hsucc_lt.le
    · have hAC : A = coreBound := by
        refine answer_eq_coreBound_iff_lhVal.2 fun x hx => ?_
        have hx' : x < L := heq.symm ▸ hx
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx'
        have hstep : lhOrbit α (n + 1) = lhVal (lhOrbit α n) + 1 := by
          simp only [lhOrbit, if_pos (hall n)]
        exact ((lhVal_strictMono hn (hall n)).le.trans_lt (lt_add_one _)).trans
          (hstep.symm.trans_lt (hall (n + 1)))
      exact Or.inr (Or.inl ⟨heq, hAC, hAC ▸ (stops_coreBound hR).1⟩)
  · push Not at hall
    let n₀ := Nat.find hall
    have hn₀_ge : A ≤ lhOrbit α n₀ := Nat.find_spec hall
    have hn₀_pos : 0 < n₀ := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | hp
      · exfalso; rw [h0] at hn₀_ge; exact hα.not_ge hn₀_ge
      · exact hp
    let m := n₀ - 1
    have hm_succ : m + 1 = n₀ := Nat.sub_add_cancel hn₀_pos
    have hm_lt : lhOrbit α m < A := not_le.1 (Nat.find_min hall (by omega))
    have hstep : lhOrbit α n₀ = lhVal (lhOrbit α m) + 1 := by
      rw [← hm_succ]; simp only [lhOrbit, if_pos hm_lt]
    have hge_lh : A ≤ lhVal (lhOrbit α m) := by
      by_contra hlt_lh
      have hlt_lh' := not_le.1 hlt_lh
      have hsucc_lt : lhVal (lhOrbit α m) + 1 < A := by
        simpa [Order.succ_eq_add_one] using answer_isSuccLimit.succ_lt hlt_lh'
      exact hsucc_lt.not_ge (hstep ▸ hn₀_ge)
    have hAC_lt : A < coreBound := hge_lh.trans_lt (lhVal_lt_coreBound hm_lt)
    have hnext_cb : lhOrbit α (n₀ + 1) = coreBound := by
      simp only [lhOrbit, if_neg (not_lt.2 hn₀_ge)]
    have hL_cb : L = coreBound :=
      le_antisymm (Ordinal.iSup_le (lhOrbit_le_coreBound hα))
        (hnext_cb ▸ Ordinal.le_iSup (lhOrbit α) (n₀ + 1))
    exact Or.inr (Or.inr ⟨hL_cb, hAC_lt, m, hm_lt, hge_lh⟩)

/-- Unconditional consequence of `lhOrbit_trichotomy`: for EVERY `α < A`,
`L := ⨆ n, lhOrbit α n` is a limit ordinal strictly above `α` (`≤ coreBound`) satisfying
`Stops R L`, `OpenWall R L`, and `Min1 (R 1) L`. -/
theorem lhOrbit_iSup_stops {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < A) :
    let L := ⨆ n : ℕ, lhOrbit α n
    α < L ∧ L ≤ coreBound ∧ IsSuccLimit L ∧ Stops R L ∧ OpenWall R L ∧ Min1 (R 1) L := by
  rcases lhOrbit_trichotomy hR hα with
    ⟨hLA, hαL, hlim, _, hS, hO, hM⟩ | ⟨hEq, hAC, hS⟩ | ⟨hEq, hAC_lt, _⟩
  · exact ⟨hαL, hLA.le.trans answer_le_coreBound, hlim, hS, hO, hM⟩
  · have hcb := stops_coreBound hR
    rw [hEq, hAC]
    exact ⟨hAC ▸ hα, le_rfl, coreBound_isSuccLimit, hcb.1, hcb.2.1, hcb.2.2⟩
  · have hcb := stops_coreBound hR
    rw [hEq]
    exact ⟨hα.trans hAC_lt, le_rfl, coreBound_isSuccLimit, hcb.1, hcb.2.1, hcb.2.2⟩

/-- **Exact `epsLhOrbit` trichotomy:** for every `α < A`, letting `E := ⨆ n, epsLhOrbit α n`,
either:
1. `E < A`, and `E` is the exact least epsilon-limit `κ`-fixed point strictly above `α`
   (i.e. `α < E`, `EpsFixKappa R E`, `∀ x < E, nextEps x < E`), with `TerminalCapClosed R E`,
   `Stops R E`, `OpenWall R E`, and `Min1 (R 1) E`;
2. `E = A`, forcing `A = coreBound`, `TerminalCapClosed R A`, and `Stops R A`; or
3. `E = coreBound`, forcing `A < coreBound` and producing an explicit step `n` with
   `epsLhOrbit α n < A ≤ lhVal (epsLhOrbit α n)`. -/
theorem epsLhOrbit_trichotomy {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < A) :
    let E := ⨆ n : ℕ, epsLhOrbit α n
    (E < A ∧ α < E ∧
      IsLeast {β : O | α < β ∧ EpsFixKappa R β ∧ ∀ x < β, nextEps x < β} E ∧
      TerminalCapClosed R E ∧ Stops R E ∧ OpenWall R E ∧ Min1 (R 1) E) ∨
    (E = A ∧ A = coreBound ∧ TerminalCapClosed R A ∧ Stops R A) ∨
    (E = coreBound ∧ A < coreBound ∧
      ∃ n : ℕ, epsLhOrbit α n < A ∧ A ≤ lhVal (epsLhOrbit α n)) := by
  intro E
  by_cases hall : ∀ n : ℕ, epsLhOrbit α n < A ∧ lhVal (epsLhOrbit α n) < A
  · have hstrict : StrictMono (epsLhOrbit α) :=
      strictMono_nat_of_lt_succ fun n => epsLhOrbit_lt_succ_of_lt_A (hall n)
    have hαE : α < E :=
      (lt_nextEps α).trans_le (Ordinal.le_iSup (epsLhOrbit α) 0)
    have hlt_n : ∀ n, epsLhOrbit α n < E := fun n =>
      (hstrict (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup (epsLhOrbit α) (n + 1))
    have hep_n : ∀ n, (ω : O) ^ epsLhOrbit α n = epsLhOrbit α n := by
      intro n
      cases n with
      | zero => exact nextEps_isEps α
      | succ k =>
        simp only [epsLhOrbit, if_pos (hall k)]
        exact nextEps_isEps _
    have hEep : (ω : O) ^ E = E := isEps_iSup hep_n
    have hEpos : (0 : O) < E := by rw [← hEep]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
    have hElim : IsSuccLimit E := hEep ▸ isSuccLimit_omega0_opow hEpos
    have hEA : E ≤ A := Ordinal.iSup_le fun n => (hall n).1.le
    have hclosed : ∀ x < E, lhVal x < E := by
      intro x hx
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
      have hstep : epsLhOrbit α (n + 1) = nextEps (lhVal (epsLhOrbit α n)) := by
        simp only [epsLhOrbit, if_pos (hall n)]
      exact ((lhVal_strictMono hn (hall n).1).le.trans_lt (lt_nextEps _)).trans
        (hstep.symm.trans_lt (hlt_n (n + 1)))
    have hnextE : ∀ x < E, nextEps x < E := by
      intro x hx
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
      exact (nextEps_le_of_lt_eps hn (hep_n n)).trans_lt (hlt_n n)
    rcases hEA.lt_or_eq with hlt | heq
    · have hfix : EpsFixKappa R E :=
        ⟨hlt, hEep, (kappaVal_eq_self_iff hR hElim hlt).2 hclosed⟩
      have hcap := (epsFixKappa_iff_terminalCapClosed hR hlt hEep).1 hfix
      have hspec := fixKappa_spec hR (epsFixKappa_imp_fixKappa hfix)
      refine Or.inl ⟨hlt, hαE, ⟨⟨hαE, hfix, hnextE⟩, ?_⟩, hcap, hspec.2.2.2 hElim, hspec.1, hspec.2.1⟩
      rintro β ⟨hαβ, ⟨hβA, hβep, hβfix⟩, hβnext⟩
      have hβpos : (0 : O) < β := by rw [← hβep]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
      have hβlim : IsSuccLimit β := hβep ▸ isSuccLimit_omega0_opow hβpos
      have hβcl := (kappaVal_eq_self_iff hR hβlim hβA).1 hβfix
      have hlt_β : ∀ n, epsLhOrbit α n < β := by
        intro n
        induction n with
        | zero => exact hβnext α hαβ
        | succ n ih =>
          simp only [epsLhOrbit, if_pos (hall n)]
          exact hβnext _ (hβcl _ ih)
      exact Ordinal.iSup_le fun n => (hlt_β n).le
    · have hAC : A = coreBound := by
        refine answer_eq_coreBound_iff_lhVal.2 fun x hx => ?_
        exact (hclosed x (heq.symm ▸ hx)).trans_eq heq
      have hcapA : TerminalCapClosed R A :=
        (lhVal_closed_iff_terminalCapClosed hR le_rfl canonicalAnswer_two_epsilon).1
          (fun x hx => (hclosed x (heq.symm ▸ hx)).trans_eq heq)
      exact Or.inr (Or.inl ⟨heq, hAC, hcapA, hAC ▸ (stops_coreBound hR).1⟩)
  · push Not at hall
    let n₀ := Nat.find hall
    have hn₀_spec : epsLhOrbit α n₀ < A → A ≤ lhVal (epsLhOrbit α n₀) := Nat.find_spec hall
    have hn₀_lt : epsLhOrbit α n₀ < A := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | hp
      · rw [h0]; exact nextEps_lt_A hα
      · have hmin := Nat.find_min hall (m := n₀ - 1) (by omega)
        push Not at hmin
        have hprev : epsLhOrbit α (n₀ - 1) < A ∧ lhVal (epsLhOrbit α (n₀ - 1)) < A := hmin
        have hs : n₀ = (n₀ - 1) + 1 := (Nat.sub_add_cancel hp).symm
        have hstep : epsLhOrbit α n₀ = nextEps (lhVal (epsLhOrbit α (n₀ - 1))) := by
          conv_lhs => rw [hs]
          simp only [epsLhOrbit]
          rw [if_pos hprev]
        rw [hstep]; exact nextEps_lt_A hprev.2
    have hge_lh : A ≤ lhVal (epsLhOrbit α n₀) := hn₀_spec hn₀_lt
    have hAC_lt : A < coreBound := hge_lh.trans_lt (lhVal_lt_coreBound hn₀_lt)
    have hnext_cb : epsLhOrbit α (n₀ + 1) = coreBound := by
      simp only [epsLhOrbit]
      rw [if_neg (fun h => h.2.not_ge hge_lh)]
    have hE_cb : E = coreBound :=
      le_antisymm (Ordinal.iSup_le (epsLhOrbit_le_coreBound hα))
        (hnext_cb ▸ Ordinal.le_iSup (epsLhOrbit α) (n₀ + 1))
    exact Or.inr (Or.inr ⟨hE_cb, hAC_lt, n₀, hn₀_lt, hge_lh⟩)

end Orbits


/-- Unconditional consequence of `epsLhOrbit_trichotomy`: for EVERY `α < A`,
`E := ⨆ n, epsLhOrbit α n` is a limit ordinal strictly above `α` (`≤ coreBound`) satisfying
`Stops R E`, `OpenWall R E`, and `Min1 (R 1) E` (and when `E ≤ A`, also `(ω : O) ^ E = E`). -/
theorem epsLhOrbit_iSup_stops {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < A) :
    let E := ⨆ n : ℕ, epsLhOrbit α n
    α < E ∧ E ≤ coreBound ∧ IsSuccLimit E ∧ Stops R E ∧ OpenWall R E ∧ Min1 (R 1) E := by
  rcases epsLhOrbit_trichotomy hR hα with
    ⟨hEA, hαE, ⟨⟨_, ⟨_, hEep, _⟩, _⟩, _⟩, _, hS, hO, hM⟩ | ⟨hEq, hAC, _, hS⟩ | ⟨hEq, hAC_lt, _⟩
  · have hEpos : (0 : O) < ⨆ n : ℕ, epsLhOrbit α n := by
      rw [← hEep]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
    exact ⟨hαE, hEA.le.trans answer_le_coreBound, hEep ▸ isSuccLimit_omega0_opow hEpos, hS, hO, hM⟩
  · have hcb := stops_coreBound hR
    rw [hEq, hAC]
    exact ⟨hAC ▸ hα, le_rfl, coreBound_isSuccLimit, hcb.1, hcb.2.1, hcb.2.2⟩
  · have hcb := stops_coreBound hR
    rw [hEq]
    exact ⟨hα.trans hAC_lt, le_rfl, coreBound_isSuccLimit, hcb.1, hcb.2.1, hcb.2.2⟩

/-- **Unconditional `α₁⁺` orbit `Stops` theorem:** at `α₁⁺ := nextEps (nativeChainIndex 1)`
(the first non-`κ`-fixed epsilon ordinal from `A-R1578`), both `⨆ n, lhOrbit α₁⁺ n` and
`⨆ n, epsLhOrbit α₁⁺ n` are unconditionally limit `Stops` / `OpenWall` / `Min1` ordinals
strictly above `α₁⁺` (and `≤ coreBound`); moreover `⨆ n, kappaOrbit R α₁⁺ n` is
unconditionally a limit `Stops` / `OpenWall` / `Min1` ordinal strictly above `α₁⁺`
(because `α₁⁺ < kappaVal R α₁⁺`), and `chainValue 3 < ⨆ n, lhOrbit α₁⁺ n`. -/
theorem alpha1Plus_orbit_stops {R : Rows} (hR : presents (· ≤ 2) false R) :
    let α₁ := nativeChainIndex 1
    let α₁p := nextEps α₁
    let K₁ := ⨆ n : ℕ, kappaOrbit R α₁p n
    let L₁ := ⨆ n : ℕ, lhOrbit α₁p n
    let E₁ := ⨆ n : ℕ, epsLhOrbit α₁p n
    α₁p < A ∧
    (α₁p < K₁ ∧ K₁ ≤ coreBound ∧ Stops R K₁ ∧ OpenWall R K₁ ∧ Min1 (R 1) K₁) ∧
    (chainValue 3 < L₁ ∧ L₁ ≤ coreBound ∧ Stops R L₁ ∧ OpenWall R L₁ ∧ Min1 (R 1) L₁) ∧
    (α₁p < E₁ ∧ E₁ ≤ coreBound ∧ Stops R E₁ ∧ OpenWall R E₁ ∧ Min1 (R 1) E₁) := by
  intro α₁ α₁p K₁ L₁ E₁
  have hα₁A : α₁ < A := nativeChainIndex_lt_A 1
  have hα₁pA : α₁p < A := nextEps_lt_A hα₁A
  have hdata := nativeChainIndex_one_data hR
  have hcv3 : chainValue 3 = α₁p * (ω + 1) := chainValue_three hR
  have hlh_α₁ : lhVal α₁ = α₁p + α₁p * (ω + 1) := hdata.2.2.2.2
  have hα₁_lt_p : α₁ < α₁p := lt_nextEps α₁
  have hcv3_lt_κ : chainValue 3 < kappaVal R α₁p := by
    have hlt := lhVal_lt_kappaVal_of_lt hR hα₁_lt_p hα₁pA
    rw [hlh_α₁] at hlt
    have hle : chainValue 3 ≤ α₁p + α₁p * (ω + 1) := by
      rw [hcv3]; exact le_add_self
    exact hle.trans_lt hlt
  have hα₁p_pos : (0 : O) < α₁p := by
    dsimp only [α₁p]; rw [← nextEps_isEps α₁]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
  have hα₁p_lt_κ : α₁p < kappaVal R α₁p := by
    have h1 : (1 : O) < ω + 1 := (Ordinal.one_lt_omega0).trans (lt_add_one _)
    have hle : α₁p ≤ chainValue 3 := by
      rw [hcv3]; calc α₁p = α₁p * 1 := (mul_one α₁p).symm
        _ ≤ α₁p * (ω + 1) := mul_le_mul_right h1.le α₁p
    exact hle.trans_lt hcv3_lt_κ
  have hK₁_spec : α₁p < K₁ ∧ K₁ ≤ coreBound ∧ Stops R K₁ ∧ OpenWall R K₁ ∧ Min1 (R 1) K₁ := by
    have hstep1 : kappaOrbit R α₁p 1 = kappaVal R α₁p := by
      simp only [kappaOrbit, if_pos hα₁pA]
    have hltK : α₁p < K₁ :=
      hα₁p_lt_κ.trans_le (hstep1 ▸ Ordinal.le_iSup (kappaOrbit R α₁p) 1)
    rcases kappaOrbit_trichotomy hR hα₁pA with
      ⟨hKA, ⟨⟨_, hKfix⟩, _⟩, hKO, hKM⟩ | ⟨hEq, hAC, hS⟩ | ⟨hEq, _, _⟩
    · have hlim_n : ∀ n, IsSuccLimit (kappaOrbit R α₁p n) := by
        intro n
        induction n with
        | zero =>
          change IsSuccLimit (nextEps α₁)
          rw [← nextEps_isEps α₁]
          exact isSuccLimit_omega0_opow hα₁p_pos
        | succ n ih =>
          simp only [kappaOrbit]
          split_ifs with hlt_n
          · rw [kappaVal_limit hR ih hlt_n]
            have hpos : (0 : O) < ⨆ x : Set.Iio (kappaOrbit R α₁p n), kappaVal R x.1 := by
              have h0lt : (0 : O) < kappaOrbit R α₁p n := ih.pos
              have h1lt : (1 : O) < kappaOrbit R α₁p n := by
                simpa [Order.succ_eq_add_one] using ih.succ_lt h0lt
              exact (zero_lt_one.trans_le (le_kappaVal hR (h1lt.trans hlt_n))).trans_le
                (Ordinal.le_iSup (fun x : Set.Iio (kappaOrbit R α₁p n) => kappaVal R x.1) ⟨1, h1lt⟩)
            refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
            intro a ha
            obtain ⟨x, hx⟩ := Ordinal.lt_iSup_iff.1 ha.lt
            have hx1 : x.1 + 1 < kappaOrbit R α₁p n := by
              simpa [Order.succ_eq_add_one] using ih.succ_lt x.2
            have hlt_k : kappaVal R x.1 < kappaVal R (x.1 + 1) :=
              kappaVal_strictMono hR (lt_add_one x.1) (hx1.trans hlt_n)
            exact ha.2 hx (hlt_k.trans_le
              (Ordinal.le_iSup (fun y : Set.Iio (kappaOrbit R α₁p n) => kappaVal R y.1) ⟨x.1 + 1, hx1⟩))
          · exact coreBound_isSuccLimit
      have hK_lim : IsSuccLimit K₁ := by
        have hpos : (0 : O) < K₁ := (hlim_n 0).pos.trans hltK
        refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
        intro a ha
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 ha.lt
        have ha_succ : a + 1 < kappaOrbit R α₁p n := by
          simpa [Order.succ_eq_add_one] using (hlim_n n).succ_lt hn
        exact ha.2 (lt_add_one a) (ha_succ.trans_le (Ordinal.le_iSup (kappaOrbit R α₁p) n))
      exact ⟨hltK, hKA.le.trans answer_le_coreBound,
        (stops_iff_min1_of_isSuccLimit hR hK_lim).2 hKM, hKO, hKM⟩
    · have hcb := stops_coreBound hR
      dsimp only [K₁]
      rw [hEq, hAC]
      exact ⟨hAC ▸ hα₁pA, le_rfl, hcb.1, hcb.2.1, hcb.2.2⟩
    · have hcb := stops_coreBound hR
      have hlt_cb : α₁p < coreBound := hEq ▸ hltK
      dsimp only [K₁]
      rw [hEq]
      exact ⟨hlt_cb, le_rfl, hcb.1, hcb.2.1, hcb.2.2⟩
  have hL₁_raw := lhOrbit_iSup_stops hR hα₁pA
  have hcv3_lt_L₁ : chainValue 3 < L₁ := by
    have hstep1 : lhOrbit α₁p 1 = lhVal α₁p + 1 := by simp only [lhOrbit, if_pos hα₁pA]
    have hle1 : lhVal α₁p + 1 ≤ L₁ := hstep1 ▸ Ordinal.le_iSup (lhOrbit α₁p) 1
    exact (hcv3_lt_κ.trans_le (kappaVal_le_lhVal hR hα₁pA)).trans
      ((lt_add_one _).trans_le hle1)
  have hE₁_raw := epsLhOrbit_iSup_stops hR hα₁pA
  exact ⟨hα₁pA, hK₁_spec,
    ⟨hcv3_lt_L₁, hL₁_raw.2.1, hL₁_raw.2.2.2.1, hL₁_raw.2.2.2.2.1, hL₁_raw.2.2.2.2.2⟩,
    ⟨hE₁_raw.1, hE₁_raw.2.1, hE₁_raw.2.2.2.1, hE₁_raw.2.2.2.2.1, hE₁_raw.2.2.2.2.2⟩⟩

/-! ### 3. 5-Way `A = C` Orbit TFAE, Cofinal Fixed-Point Equivalences, and Exact `Stops R A` Dichotomy -/

section AnswerCoreAndStopsA

/-- **5-way `A = C` TFAE via `TerminalCapClosed` and orbit boundedness:**
the following are all equivalent:
1. `A = coreBound`
2. `TerminalCapClosed R A`
3. Every `kappaOrbit` stays below `A`
4. Every `lhOrbit` stays below `A`
5. Every `epsLhOrbit` stays below `A` -/
theorem answer_eq_coreBound_tfae_orbits {R : Rows} (hR : presents (· ≤ 2) false R) :
    List.TFAE [
      A = coreBound,
      TerminalCapClosed R A,
      ∀ α < A, ∀ n : ℕ, kappaOrbit R α n < A,
      ∀ α < A, ∀ n : ℕ, lhOrbit α n < A,
      ∀ α < A, ∀ n : ℕ, epsLhOrbit α n < A
    ] := by
  tfae_have 1 → 2 := by
    intro hAC
    exact (lhVal_closed_iff_terminalCapClosed hR le_rfl canonicalAnswer_two_epsilon).1
      (answer_eq_coreBound_iff_lhVal.1 hAC)
  tfae_have 2 → 5 := by
    intro hcap α hα n
    have hcl := lhVal_lt_of_terminalCapClosed hR le_rfl canonicalAnswer_two_epsilon hcap
    induction n with
    | zero => exact nextEps_lt_A hα
    | succ n ih =>
      have hlh : lhVal (epsLhOrbit α n) < A := hcl _ ih
      simp only [epsLhOrbit]
      rw [if_pos ⟨ih, hlh⟩]
      exact nextEps_lt_A hlh
  tfae_have 5 → 4 := by
    intro h5 α hα n
    have hcl : ∀ x < A, lhVal x < A := by
      intro x hx
      by_contra hge
      have hge' := not_lt.1 hge
      have h0_lt : epsLhOrbit x 0 < A := nextEps_lt_A hx
      have hlh_ge : A ≤ lhVal (epsLhOrbit x 0) :=
        hge'.trans (lhVal_strictMono (lt_nextEps x) h0_lt).le
      have h1 : epsLhOrbit x 1 = coreBound := by
        simp only [epsLhOrbit]
        rw [if_neg (fun h => h.2.not_ge hlh_ge)]
      exact (h5 x hx 1).not_ge (h1 ▸ answer_le_coreBound)
    induction n with
    | zero => exact hα
    | succ n ih =>
      simp only [lhOrbit, if_pos ih]
      simpa [Order.succ_eq_add_one] using answer_isSuccLimit.succ_lt (hcl _ ih)
  tfae_have 4 → 3 := by
    intro h4 α hα n
    have hcl : ∀ x < A, kappaVal R x < A := by
      intro x hx
      have h1 := h4 x hx 1
      simp only [lhOrbit, if_pos hx] at h1
      exact (kappaVal_le_lhVal hR hx).trans_lt ((lt_add_one _).trans h1)
    induction n with
    | zero => exact hα
    | succ n ih =>
      simp only [kappaOrbit, if_pos ih]
      exact hcl _ ih
  tfae_have 3 → 1 := by
    intro h3
    refine (answer_eq_coreBound_iff_kappaVal hR).2 fun α hα => ?_
    have h1 := h3 α hα 1
    simpa only [kappaOrbit, if_pos hα] using h1
  tfae_finish

/-- **Exact cofinality equivalence for limit `κ`-fixed points in `A`:**
limit `κ`-fixed points are cofinal in `A` iff every `lhOrbit` has supremum strictly below `A`.
(Because `cof(A) = ω`, this is a priori stronger than `A = coreBound`, which requires only
finite-step boundedness `∀ n, lhOrbit α n < A`.) -/
theorem limitFixKappa_cofinal_iff_lhOrbit_iSup_lt {R : Rows} (hR : presents (· ≤ 2) false R) :
    (∀ α < A, ∃ β, α < β ∧ IsSuccLimit β ∧ FixKappa R β) ↔
      (∀ α < A, (⨆ n : ℕ, lhOrbit α n) < A) := by
  constructor
  · intro hcof α hα
    obtain ⟨β, hαβ, hβlim, hβA, hβfix⟩ := hcof α hα
    have hβcl := (kappaVal_eq_self_iff hR hβlim hβA).1 hβfix
    have hlt_n : ∀ n : ℕ, lhOrbit α n < β := by
      intro n
      induction n with
      | zero => exact hαβ
      | succ n ih =>
        simp only [lhOrbit, if_pos (ih.trans hβA)]
        simpa [Order.succ_eq_add_one] using hβlim.succ_lt (hβcl _ ih)
    exact (Ordinal.iSup_le fun n => (hlt_n n).le).trans_lt hβA
  · intro hsup α hα
    rcases lhOrbit_trichotomy hR hα with
      ⟨hLA, hαL, hlim, ⟨⟨_, _, hfix⟩, _⟩, _, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, hAC_lt, _⟩
    · exact ⟨⨆ n, lhOrbit α n, hαL, hlim, hfix⟩
    · exact ((hsup α hα).ne hEq).elim
    · exact ((hsup α hα).not_ge (hEq ▸ answer_le_coreBound)).elim

/-- **Exact cofinality equivalence for epsilon-limit `κ`-fixed points in `A`:**
epsilon-limit `κ`-fixed points (`EpsFixKappa R β ∧ ∀ x < β, nextEps x < β`) are cofinal in `A`
iff every `epsLhOrbit` has supremum strictly below `A`. -/
theorem epsLimitFixKappa_cofinal_iff_epsLhOrbit_iSup_lt {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    (∀ α < A, ∃ β, α < β ∧ EpsFixKappa R β ∧ ∀ x < β, nextEps x < β) ↔
      (∀ α < A, (⨆ n : ℕ, epsLhOrbit α n) < A) := by
  constructor
  · intro hcof α hα
    obtain ⟨β, hαβ, ⟨hβA, hβep, hβfix⟩, hβnext⟩ := hcof α hα
    have hβpos : (0 : O) < β := by rw [← hβep]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
    have hβlim : IsSuccLimit β := hβep ▸ isSuccLimit_omega0_opow hβpos
    have hβcl := (kappaVal_eq_self_iff hR hβlim hβA).1 hβfix
    have hlt_n : ∀ n : ℕ, epsLhOrbit α n < β := by
      intro n
      induction n with
      | zero => exact hβnext α hαβ
      | succ n ih =>
        have hltA : epsLhOrbit α n < A := ih.trans hβA
        have hlhA : lhVal (epsLhOrbit α n) < A := (hβcl _ ih).trans hβA
        simp only [epsLhOrbit]
        rw [if_pos ⟨hltA, hlhA⟩]
        exact hβnext _ (hβcl _ ih)
    exact (Ordinal.iSup_le fun n => (hlt_n n).le).trans_lt hβA
  · intro hsup α hα
    rcases epsLhOrbit_trichotomy hR hα with
      ⟨_, hαE, ⟨⟨_, hfix, hnext⟩, _⟩, _, _, _, _⟩ | ⟨hEq, _, _, _⟩ | ⟨hEq, _, _⟩
    · exact ⟨⨆ n, epsLhOrbit α n, hαE, hfix, hnext⟩
    · exact ((hsup α hα).ne hEq).elim
    · exact ((hsup α hα).not_ge (hEq ▸ answer_le_coreBound)).elim

/-- **Exact `Stops R A` characterization:** `Stops R (canonicalAnswer 2)` holds if and only if
either `A = coreBound`, or the obstructing epsilon index `α < A` satisfies `kappaVal R α = A`
(with `A ≤ lhVal α`). In particular, if `A ≠ coreBound` and the obstructing epsilon index `α`
satisfies `kappaVal R α < A ≤ lhVal α`, then `¬ Stops R A`. -/
theorem stops_canonicalAnswer_iff {R : Rows} (hR : presents (· ≤ 2) false R) :
    Stops R A ↔
      A = coreBound ∨ ∃ α < A, (ω : O) ^ α = α ∧ kappaVal R α = A ∧ A ≤ lhVal α := by
  rw [stops_iff_min1_of_isSuccLimit hR answer_isSuccLimit]
  constructor
  · intro hmin
    by_cases hAC : A = coreBound
    · exact Or.inl hAC
    · obtain ⟨α, hα, heps, _, hκle, hle_lh, hr1⟩ := obstruction hR hAC
      have hκeq : kappaVal R α = A :=
        le_antisymm hκle (not_lt.1 fun hlt => hmin _ hlt hr1)
      exact Or.inr ⟨α, hα, heps, hκeq, hle_lh⟩
  · rintro (hAC | ⟨α, hα, _, hκeq, _⟩)
    · rw [hAC]; exact coreBound_min1_of hR
    · rw [← hκeq]; exact (kappaVal_spec hR hα).1

/-- Immediate negative corollary: if `A ≠ coreBound` and an index `α < A` has
`kappaVal R α < A ≤ lhVal α`, then `¬ Stops R A` (and `¬ OpenWall R A`). -/
theorem not_stops_canonicalAnswer_of_strict_obstruction {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < A) (hκ : kappaVal R α < A) (hlh : A ≤ lhVal α) :
    ¬ Stops R A ∧ ¬ OpenWall R A := by
  have hr1 : R 1 (kappaVal R α) A :=
    (laws hR).between (kappaVal_spec hR hα).2.1.1 hκ.le hlh
  have hnot_min : ¬ Min1 (R 1) A := fun hmin => hmin _ hκ hr1
  exact ⟨fun hS => hnot_min ((stops_iff_min1_of_isSuccLimit hR answer_isSuccLimit).1 hS),
         fun hO => hnot_min ((min1_iff_openWall hR A).2 hO)⟩

end AnswerCoreAndStopsA

/-! ### 4. Exact Wilken-Tower (`W = oneInf stdΩ`) Orbit-Boundedness `Stops` Equivalences -/

section WilkenTowerOrbits

/-- Unconditionally, Wilken's tower supremum `W = oneInf stdΩ` is closed under `nextEps`. -/
theorem nextEps_lt_oneInf {x : O} (hx : x < oneInf stdΩ) : nextEps x < oneInf stdΩ := by
  have hx' : x < ⨆ n : ℕ, towerID n := by rwa [iSup_towerID]
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx'
  have hep : (ω : O) ^ towerID n = towerID n := by
    rw [towerID_eq_thetaSup]
    exact HeightTowerLocChains.isEps_thetaSup n
  exact (nextEps_le_of_lt_eps hn hep).trans_lt (towerID_lt_W n)

/-- **4-way exact Wilken-tower orbit TFAE (under `W ≤ A`):**
assuming `oneInf stdΩ ≤ A`, the following are all equivalent, and every one of them yields
`Stops R (oneInf stdΩ)`, `OpenWall R (oneInf stdΩ)`, `Min1 (R 1) (oneInf stdΩ)`, and
`oneInf stdΩ ≤ coreBound`:
1. `TerminalCapClosed R (oneInf stdΩ)`
2. `∀ x < oneInf stdΩ, lhVal x < oneInf stdΩ`
3. `∀ n k : ℕ, lhOrbit (towerID n) k < oneInf stdΩ`
4. `∀ n k : ℕ, epsLhOrbit (towerID n) k < oneInf stdΩ` -/
theorem oneInf_terminalCapClosed_tfae_orbits {R : Rows} (hR : presents (· ≤ 2) false R)
    (hWA : oneInf stdΩ ≤ A) :
    List.TFAE [
      TerminalCapClosed R (oneInf stdΩ),
      ∀ x < oneInf stdΩ, lhVal x < oneInf stdΩ,
      ∀ n k : ℕ, lhOrbit (towerID n) k < oneInf stdΩ,
      ∀ n k : ℕ, epsLhOrbit (towerID n) k < oneInf stdΩ
    ] := by
  tfae_have 1 ↔ 2 := (lhVal_closed_iff_terminalCapClosed hR hWA oneInf_isEps).symm
  tfae_have 2 → 4 := by
    intro hcl n k
    induction k with
    | zero => exact nextEps_lt_oneInf (towerID_lt_W n)
    | succ k ih =>
      have hltA : epsLhOrbit (towerID n) k < A := ih.trans_le hWA
      have hlhW : lhVal (epsLhOrbit (towerID n) k) < oneInf stdΩ := hcl _ ih
      simp only [epsLhOrbit]
      rw [if_pos ⟨hltA, hlhW.trans_le hWA⟩]
      exact nextEps_lt_oneInf hlhW
  tfae_have 4 → 3 := by
    intro h4 n k
    have hcl : ∀ x < oneInf stdΩ, lhVal x < oneInf stdΩ := by
      intro x hx
      have hx' : x < ⨆ m : ℕ, towerID m := by rwa [iSup_towerID]
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hx'
      have h1 := h4 m 1
      have h0W : epsLhOrbit (towerID m) 0 < oneInf stdΩ := nextEps_lt_oneInf (towerID_lt_W m)
      have h0A : epsLhOrbit (towerID m) 0 < A := h0W.trans_le hWA
      have hlh0_lt : lhVal (epsLhOrbit (towerID m) 0) < A := by
        by_contra hge
        have h1_cb : epsLhOrbit (towerID m) 1 = coreBound := by
          simp only [epsLhOrbit]
          rw [if_neg (fun h => hge h.2)]
        exact h1.not_ge (h1_cb ▸ hWA.trans answer_le_coreBound)
      have hstep : epsLhOrbit (towerID m) 1 = nextEps (lhVal (epsLhOrbit (towerID m) 0)) := by
        simp only [epsLhOrbit]
        rw [if_pos ⟨h0A, hlh0_lt⟩]
      have hx0 : x < epsLhOrbit (towerID m) 0 := hm.trans (lt_nextEps _)
      exact ((lhVal_strictMono hx0 h0A).trans (lt_nextEps _)).trans (hstep.symm.trans_lt h1)
    induction k with
    | zero => exact towerID_lt_W n
    | succ k ih =>
      simp only [lhOrbit, if_pos (ih.trans_le hWA)]
      simpa [Order.succ_eq_add_one] using oneInf_isSuccLimit.succ_lt (hcl _ ih)
  tfae_have 3 → 2 := by
    intro h3 x hx
    have hx' : x < ⨆ m : ℕ, towerID m := by rwa [iSup_towerID]
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hx'
    have h1 := h3 m 1
    simp only [lhOrbit, if_pos ((towerID_lt_W m).trans_le hWA)] at h1
    exact ((lhVal_strictMono hm ((towerID_lt_W m).trans_le hWA)).trans (lt_add_one _)).trans h1
  tfae_finish

/-- **Orbit-boundedness `Stops` & `W ≤ C` criterion on Wilken's tower:**
if `oneInf stdΩ ≤ A` and either `lhOrbit (towerID n)` or `epsLhOrbit (towerID n)` stays
below `oneInf stdΩ` for all `n, k`, then `TerminalCapClosed R (oneInf stdΩ)`,
`Stops R (oneInf stdΩ)`, `OpenWall R (oneInf stdΩ)`, `Min1 (R 1) (oneInf stdΩ)`, and
`oneInf stdΩ ≤ coreBound`. -/
theorem stops_oneInf_of_tower_lhOrbit_bounded {R : Rows} (hR : presents (· ≤ 2) false R)
    (hWA : oneInf stdΩ ≤ A)
    (hb : ∀ n k : ℕ, lhOrbit (towerID n) k < oneInf stdΩ) :
    TerminalCapClosed R (oneInf stdΩ) ∧ Stops R (oneInf stdΩ) ∧
      OpenWall R (oneInf stdΩ) ∧ Min1 (R 1) (oneInf stdΩ) ∧ oneInf stdΩ ≤ coreBound := by
  have hcap : TerminalCapClosed R (oneInf stdΩ) :=
    ((oneInf_terminalCapClosed_tfae_orbits hR hWA).out 2 0).1 hb
  have hst := stops_oneInf_of_terminalCapClosed hR hWA hcap
  exact ⟨hcap, hst.1, hst.2.2.1, hst.2.1, hst.2.2.2⟩

/-- Same criterion stated for `epsLhOrbit (towerID n)` with explicit cofinal epsilon-limit
`κ`-fixed points whenever each orbit supremum lies strictly below `oneInf stdΩ`. -/
theorem oneInf_epsLimitFixKappa_cofinal_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    (hWA : oneInf stdΩ ≤ A) :
    (∀ n : ℕ, ∃ β < oneInf stdΩ, towerID n < β ∧ EpsFixKappa R β ∧ ∀ x < β, nextEps x < β) ↔
      (∀ n : ℕ, (⨆ k : ℕ, epsLhOrbit (towerID n) k) < oneInf stdΩ) := by
  constructor
  · intro hcof n
    obtain ⟨β, hβW, hnβ, ⟨hβA, hβep, hβfix⟩, hβnext⟩ := hcof n
    have hβpos : (0 : O) < β := by rw [← hβep]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
    have hβlim : IsSuccLimit β := hβep ▸ isSuccLimit_omega0_opow hβpos
    have hβcl := (kappaVal_eq_self_iff hR hβlim hβA).1 hβfix
    have hlt_k : ∀ k : ℕ, epsLhOrbit (towerID n) k < β := by
      intro k
      induction k with
      | zero => exact hβnext _ hnβ
      | succ k ih =>
        have hltA : epsLhOrbit (towerID n) k < A := ih.trans hβA
        have hlhA : lhVal (epsLhOrbit (towerID n) k) < A := (hβcl _ ih).trans hβA
        simp only [epsLhOrbit]
        rw [if_pos ⟨hltA, hlhA⟩]
        exact hβnext _ (hβcl _ ih)
    exact (Ordinal.iSup_le fun k => (hlt_k k).le).trans_lt hβW
  · intro hsup n
    have htnA : towerID n < A := (towerID_lt_W n).trans_le hWA
    have hsupW : (⨆ k : ℕ, epsLhOrbit (towerID n) k) < oneInf stdΩ := hsup n
    have hsupA : (⨆ k : ℕ, epsLhOrbit (towerID n) k) < A := hsupW.trans_le hWA
    rcases epsLhOrbit_trichotomy hR htnA with
      ⟨_, hαE, ⟨⟨_, hfix, hnext⟩, _⟩, _, _, _, _⟩ | ⟨hEq, _, _, _⟩ | ⟨hEq, _, _⟩
    · exact ⟨⨆ k, epsLhOrbit (towerID n) k, hsupW, hαE, hfix, hnext⟩
    · exact (hsupA.ne hEq).elim
    · exact (hsupA.not_ge (hEq ▸ answer_le_coreBound)).elim

end WilkenTowerOrbits

/-! ### 5. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def cOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def cTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def cThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def cOmega : NONote := ⟨.oadd cOne.val 1 .zero, by decide⟩
private def cOmegaPlus1 : NONote := ⟨.oadd cOne.val 1 cOne.val, by decide⟩
private def cPowOmegaPlus1 : NONote := ⟨.oadd cOmegaPlus1.val 1 .zero, by decide⟩

/-- Pure-`R₁` `lhOrbit` step shadow at `ω^(ω + 1)`:
`endpoint (ω^(ω + 1)) = ω^(ω + 1) + ω + 2`. -/
theorem r1calc_endpoint_pow_omegaPlus1 :
    endpoint cPowOmegaPlus1.val =
      .oadd cOmegaPlus1.val 1 (.oadd cOne.val 1 cTwo.val) := by decide

theorem r1calc_interval_pow_omegaPlus1_at_wall :
    intervalCheck cPowOmegaPlus1
      ⟨.oadd cOmegaPlus1.val 1 (.oadd cOne.val 1 cTwo.val), by decide⟩ = true := by decide

/-- One step past `endpoint`: `ω^(ω + 1) + ω + 3` is the next pure-`R₁` open wall
(analogous to `lhOrbit α 1 = lhVal α + 1`). -/
theorem r1calc_interval_pow_omegaPlus1_next_wall :
    intervalCheck cPowOmegaPlus1
      ⟨.oadd cOmegaPlus1.val 1 (.oadd cOne.val 1 cThree.val), by decide⟩ = false := by decide

/-- Second orbit step shadow: at `ω^(ω + 1) + ω + 3`, `endpoint` is itself (fixed hard wall
successor), confirming the next step advances by `+ 1`. -/
theorem r1calc_endpoint_pow_omegaPlus1_next_wall :
    endpoint (.oadd cOmegaPlus1.val 1 (.oadd cOne.val 1 cThree.val)) =
      .oadd cOmegaPlus1.val 1 (.oadd cOne.val 1 cThree.val) := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightStopsKappaOrbits

#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.nativeChainIndex_isEps
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.nextEps_lt_A
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.fixKappa_iSup_of_lt_A
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.epsFixKappa_iSup_of_lt_A
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.kappaOrbit_trichotomy
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.lhOrbit_trichotomy
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.lhOrbit_iSup_stops
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.epsLhOrbit_trichotomy
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.epsLhOrbit_iSup_stops
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.alpha1Plus_orbit_stops
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.answer_eq_coreBound_tfae_orbits
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.limitFixKappa_cofinal_iff_lhOrbit_iSup_lt
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.epsLimitFixKappa_cofinal_iff_epsLhOrbit_iSup_lt
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.stops_canonicalAnswer_iff
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.not_stops_canonicalAnswer_of_strict_obstruction
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.nextEps_lt_oneInf
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.oneInf_terminalCapClosed_tfae_orbits
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.stops_oneInf_of_tower_lhOrbit_bounded
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.oneInf_epsLimitFixKappa_cofinal_iff
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.r1calc_endpoint_pow_omegaPlus1
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.r1calc_interval_pow_omegaPlus1_at_wall
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.r1calc_interval_pow_omegaPlus1_next_wall
#print axioms LogicUnity.CrossRepo.HeightStopsKappaOrbits.r1calc_endpoint_pow_omegaPlus1_next_wall

