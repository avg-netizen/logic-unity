import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
import LogicUnity.CrossRepo.RnWilkenLandmarks
import LogicUnity.CrossRepo.RnIndexOmegaOmega
import LogicUnity.CrossRepo.RnBeyondCore
import LogicUnity.CrossRepo.RnFirstPairWitness
import R1Calculator.Correctness

/-!
# Carlson–Wilken `κ`-Enumeration Normal-Function Recursion, Hard-Wall Shift Laws, `coreBound` Index Equivalences, and Complete Pure-`R₁` Calibration

Formalizes unconditionally from `presents (· ≤ 2) false rows` and `presents (· ≤ 1) false rows`
(matching Carlson 2009 [9]/[17] and Wilken 2021 §3, lines 1143–1182 & 1208–1220; zero `sorry`,
zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Abstract `≤₁`-component partition (`Laws R`, `Closed R`):**
   - `component_mem_iff`: `Min1 R κ → IsLh R κ H → (R κ y ↔ κ ≤ y ∧ y ≤ H)`.
   - `component_disjoint`: `Min1 R κ₁ → Min1 R κ₂ → IsLh R κ₁ H₁ → κ₁ < κ₂ → H₁ < κ₂`.
   - `existsUnique_component_of_bounded`: every `x` with `BoundedReach R (root R x)` lies in a
     unique closed `≤₁`-component `[κ, H]`.
   - `min1_zero`, `min1_succ_of_wall`, `isLeast_min1_gt_wall`: `0` is `≤₁`-minimal; for any
     wall `H`, `H + 1` is the least `≤₁`-minimal ordinal strictly above `H`.
2. **Normal-function recursion of Carlson's `κ`-enumeration in pure `R₂`:**
   - `canonIso : Set.Iio (canonicalAnswer 2) ≃o canonicalRange 2`, `lhVal`, `kappaVal`.
   - `kappaVal_spec`, `kappaVal_strictMono`, `lhVal_strictMono`, `le_kappaVal`, `kappaVal_le_lhVal`.
   - `kappaVal_zero`, `lhVal_zero`: `κ_0 = 0`, `lh(0) = 0`.
   - `kappaVal_succ`: `κ_{ξ + 1} = lh(κ_ξ) + 1` for all `ξ + 1 < canonicalAnswer 2`.
   - `kappaVal_limit`, `iSup_lhVal_eq_kappaVal_limit`: for every limit `λ < canonicalAnswer 2`,
     `κ_λ = ⨆_{ξ < λ} κ_ξ = ⨆_{ξ < λ} lh(κ_ξ)` (continuity / normality of `κ`).
   - `iSup_kappaVal_eq_coreBound`, `iSup_lhVal_eq_coreBound`: cofinality in `coreBound`.
   - Concrete values: `kappaVal_nat`, `lhVal_nat`, `kappaVal_omega`, `lhVal_omega`,
     `kappaVal_omega_succ`, `kappaVal_eps0`, `lhVal_eps0`.
3. **Exact hard-wall shift laws for `Min1`, `IsLh`, `root`, `lhVal`, and `kappaVal`:**
   - `min1_add_iff_of_hardWall`, `isLh_add_iff_of_hardWall`, `root_add_of_hardWall`.
   - `lhVal_add`: `lh(κ_{α + ξ}) = lh(κ_α) + lh(κ_ξ)` for all `α, ξ < canonicalAnswer 2`.
   - `kappaVal_add`: `κ_{α + ξ} = lh(κ_α) + κ_ξ` for all `α, ξ < canonicalAnswer 2` with `0 < ξ`.
4. **`coreBound` `κ`-index and structural TFAE for `unmarkedOrderType = coreBound`:**
   - `isKappaIndex_coreBound`: unconditionally `IsKappaIndex (rows 1) coreBound (canonicalAnswer 2)`.
   - `unmarkedOrderType_eq_coreBound_tfae`: exact 4-way equivalence characterizing
     `unmarkedOrderType = coreBound` (Wilken's "`κ` has domain `1^∞`").
5. **Complete pure-`R₁` `κ`/`lh` calibration (`presents (· ≤ 1) false rows`) + `R1Calculator` checks:**
   - `pureR1_rows1_iff`: `rows 1 x y ↔ PureR1.R1 x y` for every pure-`R₁` presentation.
   - `pureR1_laws`, `pureR1_closed`, `pureR1_eps0_reaches`, `pureR1_min1_eps0`.
   - `pureR1_isGreatest_min1`: `ε₀` is the greatest `≤₁`-minimal ordinal in pure `R₁`.
   - `pureR1_root_eq_eps0_iff`, `pureR1_boundedReach_root_iff`, `pureR1_wall_lt_eps0`.
   - `pureR1_isKappaIndex_eps0`: `IsKappaIndex (rows 1) ε₀ ε₀` (`dom(κ) = ε₀ + 1`, `κ_{ε₀} = ε₀`).
   - `R1Calculator` `by decide` checks for `0, 1, 2, ω, ω+1, ω+2, ω², ω^ω`.
-/

namespace LogicUnity.CrossRepo.RnKappaRecursion

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall shift_row hardWall_zero)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedMaxima unmarkedOrderType
  unmarkedMaxima_cofinal_coreBound unmarkedOrderType_le_coreBound)
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws (canonicalAnswer_two_eq_unmarkedOrderType
  canonicalAnswer_two_add_indecomp zero_mem_canonicalRange addRange valueIndex_add)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnIndexOmegaOmega (idxBelow idxBelow_eq_valueIndex
  succ_valueIndex_le_idxBelow)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_pos coreBound_min1_of coreBound_rowOne_all)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Abstract `≤₁`-component partition & successor minimality -/

section AbstractComponents

variable {R : O → O → Prop}

/-- `0` is always `≤₁`-minimal. -/
theorem min1_zero : Min1 R 0 := fun _ hu => (not_lt_zero hu).elim

/-- The `≤₁`-component of a `≤₁`-minimal `κ` with `H = lh(κ)` is the closed interval `[κ, H]`. -/
theorem component_mem_iff (L : Laws R) {κ H : O} (h : IsLh R κ H) (y : O) :
    R κ y ↔ κ ≤ y ∧ y ≤ H :=
  ⟨fun hy => ⟨L.le hy, h.2 hy⟩, fun ⟨h1, h2⟩ => L.between h.1 h1 h2⟩

/-- Distinct `≤₁`-components are strictly disjoint: `κ₁ < κ₂` implies `lh(κ₁) < κ₂`. -/
theorem component_disjoint (L : Laws R) {κ₁ κ₂ H₁ : O} (hκ₂ : Min1 R κ₂)
    (h₁ : IsLh R κ₁ H₁) (hlt : κ₁ < κ₂) : H₁ < κ₂ := by
  by_contra hle
  exact hκ₂ κ₁ hlt (L.between h₁.1 hlt.le (not_lt.1 hle))

/-- Every `x` whose root has bounded reach lies in a unique closed `≤₁`-component `[κ, H]`. -/
theorem existsUnique_component_of_bounded (L : Laws R) (hC : Closed R) {x : O}
    (hb : BoundedReach R (root R x)) :
    ∃! p : O × O, Min1 R p.1 ∧ IsLh R p.1 p.2 ∧ p.1 ≤ x ∧ x ≤ p.2 := by
  obtain ⟨H, hH⟩ := exists_isLh L hC hb
  refine ⟨(root R x, H), ⟨root_min L x, hH, root_le L x, hH.2 (root_mem L x)⟩, ?_⟩
  rintro ⟨κ', H'⟩ ⟨hκ', hH', hκ'x, hxH'⟩
  have h1 : R κ' x := L.between hH'.1 hκ'x hxH'
  have hroot_le : root R x ≤ κ' := root_le_of h1
  have hκ'_le : κ' ≤ root R x := by
    by_contra hlt
    have hdisj := component_disjoint L hκ' hH (not_le.1 hlt)
    exact hdisj.not_ge (hκ'x.trans (hH.2 (root_mem L x)))
  have hκeq : κ' = root R x := le_antisymm hκ'_le hroot_le
  subst hκeq
  exact Prod.ext rfl (hH'.unique hH)

/-- The successor of any wall is `≤₁`-minimal. -/
theorem min1_succ_of_wall {H : O} (hW : Wall R H) : Min1 R (H + 1) := by
  intro u hu hru
  have huH : u ≤ H := by
    rw [← Order.succ_eq_add_one] at hu
    exact Order.le_of_lt_succ hu
  exact hW u huH (H + 1) (lt_add_one H) hru

/-- For any wall `H`, `H + 1` is the least `≤₁`-minimal ordinal strictly above `H`. -/
theorem isLeast_min1_gt_wall {H : O} (hW : Wall R H) :
    IsLeast {κ : O | Min1 R κ ∧ H < κ} (H + 1) :=
  ⟨⟨min1_succ_of_wall hW, lt_add_one H⟩, fun _ hκ => Order.add_one_le_of_lt hκ.2⟩

/-- For any `≤₁`-minimal `κ` with `H = lh(κ)`, `H + 1` is the least `≤₁`-minimal ordinal
strictly above `κ`. -/
theorem isLeast_min1_gt_of_isLh (L : Laws R) {κ H : O} (hκ : Min1 R κ) (hH : IsLh R κ H) :
    IsLeast {κ' : O | Min1 R κ' ∧ κ < κ'} (H + 1) := by
  refine ⟨⟨min1_succ_of_wall (wall_of_isLh L hκ hH), (L.le hH.1).trans_lt (lt_add_one H)⟩, ?_⟩
  intro κ' ⟨hκ', hlt⟩
  exact Order.add_one_le_of_lt (component_disjoint L hκ' hH hlt)

end AbstractComponents

/-! ### 2. Normal-function recursion for Carlson's `κ`-enumeration in pure `R₂` -/

section KappaRecursionR2

variable {rows : Rows}

/-- Order isomorphism `Iio (canonicalAnswer 2) ≃o canonicalRange 2`, inverse to `valueIndex`. -/
noncomputable def canonIso : Set.Iio (canonicalAnswer 2) ≃o canonicalRange 2 :=
  (StrictMono.orderIsoOfSurjective
    (fun v : canonicalRange 2 =>
      (⟨valueIndex v, valueIndex_lt_answer v⟩ : Set.Iio (canonicalAnswer 2)))
    (fun a b hab => Subtype.mk_lt_mk.2 ((RnEncoderCore.idx_lt a b).2 hab))
    (fun i => by
      obtain ⟨v, hv⟩ := valueIndex_surjective_below i.2
      exact ⟨v, Subtype.ext hv⟩)).symm

theorem valueIndex_canonIso (i : Set.Iio (canonicalAnswer 2)) :
    valueIndex (canonIso i) = i.1 := by
  have h := canonIso.symm_apply_apply i
  exact congrArg Subtype.val h

theorem canonIso_valueIndex (v : canonicalRange 2) :
    canonIso ⟨valueIndex v, valueIndex_lt_answer v⟩ = v :=
  canonIso.apply_symm_apply v

/-- The `ξ`-th canonical value `lh(κ_ξ)` for `ξ < canonicalAnswer 2` (and `coreBound` above). -/
noncomputable def lhVal (ξ : O) : O :=
  if h : ξ < canonicalAnswer 2 then (canonIso ⟨ξ, h⟩).1 else coreBound

/-- Carlson's `ξ`-th `≤₁`-minimal ordinal `κ_ξ` for `ξ < canonicalAnswer 2` (and `coreBound` above). -/
noncomputable def kappaVal (rows : Rows) (ξ : O) : O :=
  if h : ξ < canonicalAnswer 2 then root (rows 1) (canonIso ⟨ξ, h⟩).1 else coreBound

theorem lhVal_mem {ξ : O} (hξ : ξ < canonicalAnswer 2) : lhVal ξ ∈ canonicalRange 2 := by
  simp only [lhVal, dif_pos hξ]
  exact (canonIso ⟨ξ, hξ⟩).2

theorem lhVal_lt_coreBound {ξ : O} (hξ : ξ < canonicalAnswer 2) : lhVal ξ < coreBound :=
  canonical_lt_coreBound ⟨lhVal ξ, lhVal_mem hξ⟩

theorem valueIndex_lhVal {ξ : O} (hξ : ξ < canonicalAnswer 2) :
    valueIndex ⟨lhVal ξ, lhVal_mem hξ⟩ = ξ := by
  have heq : (⟨lhVal ξ, lhVal_mem hξ⟩ : canonicalRange 2) = canonIso ⟨ξ, hξ⟩ := by
    apply Subtype.ext; simp [lhVal, dif_pos hξ]
  rw [heq, valueIndex_canonIso]

theorem lhVal_valueIndex (v : canonicalRange 2) : lhVal (valueIndex v) = v.1 := by
  simp only [lhVal, dif_pos (valueIndex_lt_answer v)]
  exact congrArg Subtype.val (canonIso_valueIndex v)

theorem kappaVal_eq_root_lhVal (rows : Rows) {ξ : O} (hξ : ξ < canonicalAnswer 2) :
    kappaVal rows ξ = root (rows 1) (lhVal ξ) := by
  simp [kappaVal, lhVal, dif_pos hξ]

theorem kappaVal_spec (hR : presents (· ≤ 2) false rows) {ξ : O} (hξ : ξ < canonicalAnswer 2) :
    Min1 (rows 1) (kappaVal rows ξ) ∧
      IsLh (rows 1) (kappaVal rows ξ) (lhVal ξ) ∧
      IsKappaIndex (rows 1) (kappaVal rows ξ) ξ := by
  rw [kappaVal_eq_root_lhVal rows hξ]
  let v : canonicalRange 2 := ⟨lhVal ξ, lhVal_mem hξ⟩
  have hroot := canonical_root hR v
  have hk := isKappaIndex_valueIndex hR v
  rw [valueIndex_lhVal hξ] at hk
  exact ⟨hroot.1, hroot.2, hk⟩

theorem kappaVal_lt_coreBound (hR : presents (· ≤ 2) false rows) {ξ : O}
    (hξ : ξ < canonicalAnswer 2) : kappaVal rows ξ < coreBound :=
  (laws hR).le (kappaVal_spec hR hξ).2.1.1 |>.trans_lt (lhVal_lt_coreBound hξ)

theorem lhVal_strictMono {α β : O} (hαβ : α < β) (hβ : β < canonicalAnswer 2) :
    lhVal α < lhVal β := by
  have hα : α < canonicalAnswer 2 := hαβ.trans hβ
  simp only [lhVal, dif_pos hα, dif_pos hβ]
  exact canonIso.strictMono (Subtype.mk_lt_mk.2 hαβ)

theorem kappaVal_strictMono (hR : presents (· ≤ 2) false rows) {α β : O}
    (hαβ : α < β) (hβ : β < canonicalAnswer 2) : kappaVal rows α < kappaVal rows β := by
  have hα : α < canonicalAnswer 2 := hαβ.trans hβ
  rw [kappaVal_eq_root_lhVal rows hα, kappaVal_eq_root_lhVal rows hβ]
  exact (root_lt_root_iff (laws hR)
    (canonical_hardWall hR ⟨lhVal α, lhVal_mem hα⟩)
    (canonical_hardWall hR ⟨lhVal β, lhVal_mem hβ⟩)).2 (lhVal_strictMono hαβ hβ)

theorem lhVal_lt_kappaVal_of_lt (hR : presents (· ≤ 2) false rows) {α β : O}
    (hαβ : α < β) (hβ : β < canonicalAnswer 2) : lhVal α < kappaVal rows β := by
  have hα : α < canonicalAnswer 2 := hαβ.trans hβ
  exact component_disjoint (laws hR) (kappaVal_spec hR hβ).1 (kappaVal_spec hR hα).2.1
    (kappaVal_strictMono hR hαβ hβ)

theorem kappaVal_le_lhVal (hR : presents (· ≤ 2) false rows) {ξ : O}
    (hξ : ξ < canonicalAnswer 2) : kappaVal rows ξ ≤ lhVal ξ :=
  (laws hR).le (kappaVal_spec hR hξ).2.1.1

theorem le_kappaVal (hR : presents (· ≤ 2) false rows) :
    ∀ {ξ : O}, ξ < canonicalAnswer 2 → ξ ≤ kappaVal rows ξ := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hξ
    by_contra hlt
    have hlt' : kappaVal rows ξ < ξ := not_le.1 hlt
    have hstep : kappaVal rows ξ ≤ kappaVal rows (kappaVal rows ξ) :=
      ih (kappaVal rows ξ) hlt' (hlt'.trans hξ)
    exact (kappaVal_strictMono hR hlt' hξ).not_ge hstep

theorem zero_lt_canonicalAnswer_two : (0 : O) < canonicalAnswer 2 := by
  have h0 : (0 : O) ∈ canonicalRange 2 := zero_mem_canonicalRange
  have hlt := valueIndex_lt_answer ⟨0, h0⟩
  exact zero_le.trans_lt hlt

/-- **Base case:** `lh(κ_0) = 0`. -/
theorem lhVal_zero : lhVal 0 = 0 := by
  have h0 : (0 : O) ∈ canonicalRange 2 := zero_mem_canonicalRange
  have hidx : valueIndex ⟨0, h0⟩ = 0 := by
    by_contra hne
    have hpos : (0 : O) < valueIndex ⟨0, h0⟩ := pos_iff_ne_zero.2 hne
    obtain ⟨w, hw⟩ := valueIndex_surjective_below (hpos.trans (valueIndex_lt_answer ⟨0, h0⟩))
    have hlt : valueIndex w < valueIndex ⟨0, h0⟩ := hw.symm ▸ hpos
    exact not_lt_zero (Subtype.mk_lt_mk.1 ((RnEncoderCore.idx_lt w ⟨0, h0⟩).1 hlt))
  simpa [hidx] using lhVal_valueIndex ⟨0, h0⟩

/-- **Base case:** `κ_0 = 0`. -/
theorem kappaVal_zero (hR : presents (· ≤ 2) false rows) : kappaVal rows 0 = 0 := by
  have hle := kappaVal_le_lhVal hR zero_lt_canonicalAnswer_two
  rw [lhVal_zero] at hle
  exact le_antisymm hle zero_le

/-- **Successor recursion:** `κ_{ξ + 1} = lh(κ_ξ) + 1` for all `ξ + 1 < canonicalAnswer 2`. -/
theorem kappaVal_succ (hR : presents (· ≤ 2) false rows) {ξ : O}
    (hξ1 : ξ + 1 < canonicalAnswer 2) :
    kappaVal rows (ξ + 1) = lhVal ξ + 1 := by
  have hξ : ξ < canonicalAnswer 2 := (lt_add_one ξ).trans hξ1
  have hW : HardWall rows (lhVal ξ) := canonical_hardWall hR ⟨lhVal ξ, lhVal_mem hξ⟩
  have hge : lhVal ξ + 1 ≤ kappaVal rows (ξ + 1) :=
    Order.add_one_le_of_lt (lhVal_lt_kappaVal_of_lt hR (lt_add_one ξ) hξ1)
  refine le_antisymm ?_ hge
  by_contra hlt
  have hlt' : lhVal ξ + 1 < kappaVal rows (ξ + 1) := not_le.1 hlt
  rw [kappaVal_eq_root_lhVal rows hξ1] at hlt'
  obtain ⟨H', hW', hH'lt, hH'root⟩ :=
    exists_wall_of_min_lt_root (laws hR) (closed hR) (min1_succ_of_wall hW) hlt'
  have hH'mem : H' ∈ canonicalRange 2 :=
    (mem_canonicalRange_iff hR).2 ⟨hH'lt.trans (lhVal_lt_coreBound hξ1), hW'⟩
  have h1 : lhVal ξ < H' := (lt_add_one (lhVal ξ)).trans_le (hH'root ▸ root_le (laws hR) H')
  have hidx1 : ξ < valueIndex ⟨H', hH'mem⟩ := by
    rw [← valueIndex_lhVal hξ]
    exact (RnEncoderCore.idx_lt ⟨lhVal ξ, lhVal_mem hξ⟩ ⟨H', hH'mem⟩).2 h1
  have hidx2 : valueIndex ⟨H', hH'mem⟩ < ξ + 1 := by
    rw [← valueIndex_lhVal hξ1]
    exact (RnEncoderCore.idx_lt ⟨H', hH'mem⟩ ⟨lhVal (ξ + 1), lhVal_mem hξ1⟩).2 hH'lt
  exact (Order.add_one_le_of_lt hidx1).not_gt hidx2

/-- **Limit continuity (normality of `κ`):** for every limit `λ < canonicalAnswer 2`,
`κ_λ = ⨆_{ξ < λ} κ_ξ = ⨆_{ξ < λ} lh(κ_ξ)`. -/
theorem kappaVal_limit (hR : presents (· ≤ 2) false rows) {lam : O}
    (hlim : IsSuccLimit lam) (hlam : lam < canonicalAnswer 2) :
    kappaVal rows lam = ⨆ ξ : Set.Iio lam, kappaVal rows ξ.1 := by
  haveI : Small.{0} (Set.Iio lam) := small_Iio lam
  set S : O := ⨆ ξ : Set.Iio lam, kappaVal rows ξ.1
  have hle : S ≤ kappaVal rows lam :=
    ciSup_le' fun ξ => (kappaVal_strictMono hR ξ.2 hlam).le
  have hS_lim : IsLimitOfHardWalls rows S := by
    refine ⟨?_, fun α hα => ?_⟩
    · have h0 : (0 : O) < lam := hlim.bot_lt
      have h1 : (1 : O) < lam := by simpa [Order.succ_eq_add_one] using hlim.succ_lt h0
      have hpos : (0 : O) < kappaVal rows 1 :=
        (kappaVal_zero hR) ▸ kappaVal_strictMono hR zero_lt_one (h1.trans hlam)
      exact hpos.trans_le (le_ciSup Ordinal.bddAbove_of_small (⟨1, h1⟩ : Set.Iio lam))
    · obtain ⟨⟨ξ, hξ⟩, hαξ⟩ := Ordinal.lt_iSup_iff.1 hα
      have hξ1 : ξ + 1 < lam := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hξ
      have hH_lt : lhVal ξ < S := by
        have hlt : lhVal ξ < kappaVal rows (ξ + 1) :=
          lhVal_lt_kappaVal_of_lt hR (lt_add_one ξ) (hξ1.trans hlam)
        exact hlt.trans_le (le_ciSup Ordinal.bddAbove_of_small (⟨ξ + 1, hξ1⟩ : Set.Iio lam))
      exact ⟨lhVal ξ, hαξ.trans_le (kappaVal_le_lhVal hR (hξ.trans hlam)), hH_lt,
        canonical_hardWall hR ⟨lhVal ξ, lhVal_mem (hξ.trans hlam)⟩⟩
  refine le_antisymm ?_ hle
  by_contra hlt
  have hlt' : S < kappaVal rows lam := not_le.1 hlt
  rw [kappaVal_eq_root_lhVal rows hlam] at hlt'
  obtain ⟨H', hW', hH'lt, hH'root⟩ :=
    exists_wall_of_min_lt_root (laws hR) (closed hR) (limit_min1 hS_lim) hlt'
  have hH'mem : H' ∈ canonicalRange 2 :=
    (mem_canonicalRange_iff hR).2 ⟨hH'lt.trans (lhVal_lt_coreBound hlam), hW'⟩
  have hidx_lt : valueIndex ⟨H', hH'mem⟩ < lam := by
    rw [← valueIndex_lhVal hlam]
    exact (RnEncoderCore.idx_lt ⟨H', hH'mem⟩ ⟨lhVal lam, lhVal_mem hlam⟩).2 hH'lt
  set η := valueIndex ⟨H', hH'mem⟩
  have hη1 : η + 1 < lam := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hidx_lt
  have hH'eq : H' = lhVal η := (lhVal_valueIndex ⟨H', hH'mem⟩).symm
  have hlt_S : H' < S := by
    rw [hH'eq]
    exact (lhVal_lt_kappaVal_of_lt hR (lt_add_one η) (hη1.trans hlam)).trans_le
      (le_ciSup Ordinal.bddAbove_of_small (⟨η + 1, hη1⟩ : Set.Iio lam))
  exact hlt_S.not_ge (hH'root ▸ root_le (laws hR) H')

theorem iSup_lhVal_eq_kappaVal_limit (hR : presents (· ≤ 2) false rows) {lam : O}
    (hlim : IsSuccLimit lam) (hlam : lam < canonicalAnswer 2) :
    (⨆ ξ : Set.Iio lam, lhVal ξ.1) = kappaVal rows lam := by
  haveI : Small.{0} (Set.Iio lam) := small_Iio lam
  rw [kappaVal_limit hR hlim hlam]
  refine le_antisymm ?_ ?_
  · refine ciSup_le' fun ξ => ?_
    have hξ1 : ξ.1 + 1 < lam := by simpa [Order.succ_eq_add_one] using hlim.succ_lt ξ.2
    exact (lhVal_lt_kappaVal_of_lt hR (lt_add_one ξ.1) (hξ1.trans hlam)).le.trans
      (le_ciSup Ordinal.bddAbove_of_small (⟨ξ.1 + 1, hξ1⟩ : Set.Iio lam))
  · refine ciSup_le' fun ξ => ?_
    exact (kappaVal_le_lhVal hR (ξ.2.trans hlam)).trans
      (le_ciSup Ordinal.bddAbove_of_small (ξ : Set.Iio lam))

private theorem one_lt_canonicalAnswer_two : (1 : O) < canonicalAnswer 2 := by
  have hP : (ε₀ : O) < canonicalAnswer 2 := by
    rw [← RnIndexCalibration.valueIndex_P]
    exact valueIndex_lt_answer RnIndexCalibration.Pv
  have h1 : (1 : O) < ε₀ := Ordinal.lt_epsilon_zero.2 ⟨2, by simp [one_lt_omega0]⟩
  exact h1.trans hP

private theorem add_one_lt_canonicalAnswer_two {α : O} (hα : α < canonicalAnswer 2) :
    α + 1 < canonicalAnswer 2 := by
  calc α + 1 < α + canonicalAnswer 2 := (add_lt_add_iff_left α).2 one_lt_canonicalAnswer_two
    _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp hα

/-- Both `κ_ξ` and `lh(κ_ξ)` are cofinal in `coreBound` as `ξ` ranges below `canonicalAnswer 2`. -/
theorem iSup_lhVal_eq_coreBound :
    (⨆ ξ : Set.Iio (canonicalAnswer 2), lhVal ξ.1) = coreBound := by
  haveI : Small.{0} (Set.Iio (canonicalAnswer 2)) := small_Iio _
  refine le_antisymm (ciSup_le' fun ξ => (lhVal_lt_coreBound ξ.2).le) ?_
  refine le_of_forall_lt fun α hα => ?_
  obtain ⟨H, hH, hαH⟩ := unmarkedMaxima_cofinal_coreBound hα
  rw [← canonicalRange_two_eq] at hH
  let v : canonicalRange 2 := ⟨H, hH⟩
  have hlt : valueIndex v + 1 < canonicalAnswer 2 :=
    add_one_lt_canonicalAnswer_two (valueIndex_lt_answer v)
  have hH_lt : H < lhVal (valueIndex v + 1) := by
    change v.1 < lhVal (valueIndex v + 1)
    rw [← lhVal_valueIndex v]
    exact lhVal_strictMono (lt_add_one _) hlt
  exact (hαH.trans_lt hH_lt).trans_le
    (le_ciSup Ordinal.bddAbove_of_small (⟨valueIndex v + 1, hlt⟩ : Set.Iio (canonicalAnswer 2)))

theorem iSup_kappaVal_eq_coreBound (hR : presents (· ≤ 2) false rows) :
    (⨆ ξ : Set.Iio (canonicalAnswer 2), kappaVal rows ξ.1) = coreBound := by
  haveI : Small.{0} (Set.Iio (canonicalAnswer 2)) := small_Iio _
  rw [← iSup_lhVal_eq_coreBound]
  refine le_antisymm ?_ ?_
  · refine ciSup_le' fun ξ =>
      (kappaVal_le_lhVal hR ξ.2).trans
        (le_ciSup Ordinal.bddAbove_of_small (ξ : Set.Iio (canonicalAnswer 2)))
  · refine ciSup_le' fun ξ => ?_
    have hξ1 : ξ.1 + 1 < canonicalAnswer 2 := add_one_lt_canonicalAnswer_two ξ.2
    exact (lhVal_lt_kappaVal_of_lt hR (lt_add_one ξ.1) hξ1).le.trans
      (le_ciSup Ordinal.bddAbove_of_small (⟨ξ.1 + 1, hξ1⟩ : Set.Iio (canonicalAnswer 2)))

/-! #### Concrete landmarks in the `kappaVal` / `lhVal` API -/

theorem lt_canonicalAnswer_of_le_eps0 {α : O} (hα : α ≤ ε₀) : α < canonicalAnswer 2 := by
  have hP : (ε₀ : O) < canonicalAnswer 2 := by
    rw [← RnIndexCalibration.valueIndex_P]
    exact valueIndex_lt_answer RnIndexCalibration.Pv
  exact hα.trans_lt hP

theorem kappaVal_eps0 (hR : presents (· ≤ 2) false rows) : kappaVal rows ε₀ = ε₀ := by
  have hlt := lt_canonicalAnswer_of_le_eps0 le_rfl
  have hidx : valueIndex RnIndexCalibration.Pv = ε₀ := RnIndexCalibration.valueIndex_P
  have hlh : lhVal ε₀ = RnIndexCalibration.Pv.1 := by
    rw [← hidx, lhVal_valueIndex]
  rw [kappaVal_eq_root_lhVal rows hlt, hlh]
  exact RnWilkenLandmarks.root_P hR

theorem lhVal_eps0 : lhVal ε₀ = ε₀ * (ω + 1) := by
  have hidx : valueIndex RnIndexCalibration.Pv = ε₀ := RnIndexCalibration.valueIndex_P
  nth_rw 1 [← hidx]
  rw [lhVal_valueIndex]
  exact RnSerialCalibration.P_eq

/-! ### 3. Exact hard-wall shift laws for `Min1`, `IsLh`, `root`, `lhVal`, and `kappaVal` -/

/-- For any hard wall `H` and `0 < x`, `H + x` is `≤₁`-minimal iff `x` is `≤₁`-minimal. -/
theorem min1_add_iff_of_hardWall (hR : presents (· ≤ 2) false rows) {H x : O}
    (hH : HardWall rows H) (hx : 0 < x) :
    Min1 (rows 1) (H + x) ↔ Min1 (rows 1) x := by
  constructor
  · intro hm u hu hr
    have hle : u ≤ x := hu.le
    exact hm (H + u) ((add_lt_add_iff_left H).2 hu)
      ((shift_row hR hH (Or.inl rfl) hle).2 hr)
  · intro hm u hu hr
    rcases le_or_gt u H with huH | hHu
    · exact hH u huH (H + x) (lt_add_of_pos_right H hx) hr
    · have hv : H + (u - H) = u := Ordinal.add_sub_cancel_of_le hHu.le
      rw [← hv] at hu hr
      have hvx : u - H < x := (add_lt_add_iff_left H).1 hu
      exact hm (u - H) hvx ((shift_row hR hH (Or.inl rfl) hvx.le).1 hr)

/-- For any hard wall `H` and `x ≤ y`, `IsLh (H + x) (H + y) ↔ IsLh x y`. -/
theorem isLh_add_iff_of_hardWall (hR : presents (· ≤ 2) false rows) {H x y : O}
    (hH : HardWall rows H) (hxy : x ≤ y) :
    IsLh (rows 1) (H + x) (H + y) ↔ IsLh (rows 1) x y := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨(shift_row hR hH (Or.inl rfl) hxy).1 h1, fun z hz => ?_⟩
    have hxz : x ≤ z := (laws hR).le hz
    have hHz : rows 1 (H + x) (H + z) := (shift_row hR hH (Or.inl rfl) hxz).2 hz
    exact (add_le_add_iff_left H).1 (h2 hHz)
  · intro ⟨h1, h2⟩
    refine ⟨(shift_row hR hH (Or.inl rfl) hxy).2 h1, fun z hz => ?_⟩
    have hle : H + x ≤ z := (laws hR).le hz
    have hv : H + (z - H) = z := Ordinal.add_sub_cancel_of_le (le_self_add.trans hle)
    rw [← hv] at hle hz ⊢
    have hxv : x ≤ z - H := (add_le_add_iff_left H).1 hle
    exact (add_le_add_iff_left H).2 (h2 ((shift_row hR hH (Or.inl rfl) hxv).1 hz))

/-- For any hard wall `H` and `0 < x`, `root (H + x) = H + root x`. -/
theorem root_add_of_hardWall (hR : presents (· ≤ 2) false rows) {H x : O}
    (hH : HardWall rows H) (hx : 0 < x) :
    root (rows 1) (H + x) = H + root (rows 1) x := by
  have hmem : rows 1 (H + root (rows 1) x) (H + x) :=
    (shift_row hR hH (Or.inl rfl) (root_le (laws hR) x)).2 (root_mem (laws hR) x)
  refine le_antisymm (root_le_of hmem) ?_
  have hr : rows 1 (root (rows 1) (H + x)) (H + x) := root_mem (laws hR) (H + x)
  have hgt : H < root (rows 1) (H + x) := by
    by_contra hle
    exact hH _ (not_lt.1 hle) (H + x) (lt_add_of_pos_right H hx) hr
  have hv : H + (root (rows 1) (H + x) - H) = root (rows 1) (H + x) :=
    Ordinal.add_sub_cancel_of_le hgt.le
  rw [← hv] at hr ⊢
  have hvx : root (rows 1) (H + x) - H ≤ x := (add_le_add_iff_left H).1 ((laws hR).le hr)
  exact (add_le_add_iff_left H).2 (root_le_of ((shift_row hR hH (Or.inl rfl) hvx).1 hr))

/-- **Shift-additivity of `lh(κ_ξ)`:** `lh(κ_{α + ξ}) = lh(κ_α) + lh(κ_ξ)` for all
`α, ξ < canonicalAnswer 2`. -/
theorem lhVal_add {α ξ : O} (hα : α < canonicalAnswer 2) (hξ : ξ < canonicalAnswer 2) :
    lhVal (α + ξ) = lhVal α + lhVal ξ := by
  let a : canonicalRange 2 := ⟨lhVal α, lhVal_mem hα⟩
  let b : canonicalRange 2 := ⟨lhVal ξ, lhVal_mem hξ⟩
  have hsum : valueIndex (addRange a b) = α + ξ := by
    rw [valueIndex_add a b, valueIndex_lhVal hα, valueIndex_lhVal hξ]
  have h1 := lhVal_valueIndex (addRange a b)
  rw [hsum] at h1
  exact h1

/-- **Shift-additivity of `κ_ξ`:** `κ_{α + ξ} = lh(κ_α) + κ_ξ` for all
`α, ξ < canonicalAnswer 2` with `0 < ξ`. -/
theorem kappaVal_add (hR : presents (· ≤ 2) false rows) {α ξ : O}
    (hα : α < canonicalAnswer 2) (hξ : ξ < canonicalAnswer 2) (hξpos : 0 < ξ) :
    kappaVal rows (α + ξ) = lhVal α + kappaVal rows ξ := by
  have hsum_lt : α + ξ < canonicalAnswer 2 := by
    calc α + ξ < α + canonicalAnswer 2 := (add_lt_add_iff_left α).2 hξ
      _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp hα
  have hlh_pos : (0 : O) < lhVal ξ := by
    rw [← lhVal_zero]
    exact lhVal_strictMono hξpos hξ
  rw [kappaVal_eq_root_lhVal rows hsum_lt, lhVal_add hα hξ,
    root_add_of_hardWall hR (canonical_hardWall hR ⟨lhVal α, lhVal_mem hα⟩) hlh_pos,
    ← kappaVal_eq_root_lhVal rows hξ]

/-! #### Concrete `< ε₀` landmarks in pure `R₂` (using `R1Calculator` + recursion + shift-additivity) -/

/-- Below `ε₀`, row 1 of any pure-`R₂` presentation agrees with `R1Calculator.endpointNF`
for `IsLh`. -/
theorem pureR2_isLh_note (hR : presents (· ≤ 2) false rows) (a : NONote) :
    IsLh (rows 1) a.repr (R1Calculator.endpointNF a).repr := by
  have hend_lt : (R1Calculator.endpointNF a).repr < ε₀ :=
    RnLowChains.note_repr_lt_epsilon (R1Calculator.endpointNF a).val
  have hend_le_P : (R1Calculator.endpointNF a).repr ≤ RnSerialCalibration.P :=
    hend_lt.le.trans RnIndexCalibration.eps_lt_P.le
  have hg := R1Calculator.PureR1.endpoint_isGreatest a
  refine ⟨(RnSerialCalibration.agree_P hR hend_le_P).2 hg.1, fun y hy => ?_⟩
  by_contra hgt
  have hlt : (R1Calculator.endpointNF a).repr < y := not_le.1 hgt
  have h1le : (R1Calculator.endpointNF a).repr + 1 ≤ y := Order.add_one_le_of_lt hlt
  have h1P : (R1Calculator.endpointNF a).repr + 1 ≤ RnSerialCalibration.P :=
    (Order.add_one_le_of_lt hend_lt).trans RnIndexCalibration.eps_lt_P.le
  have ha1 : a.repr ≤ (R1Calculator.endpointNF a).repr + 1 :=
    (R1Calculator.repr_le_endpoint a.property).trans le_self_add
  have hr1 : rows 1 a.repr ((R1Calculator.endpointNF a).repr + 1) :=
    (laws hR).between hy ha1 h1le
  have hpure : R1Calculator.PureR1.R1 a.repr ((R1Calculator.endpointNF a).repr + 1) :=
    (RnSerialCalibration.agree_P hR h1P).1 hr1
  exact (lt_add_one _).not_ge (hg.2 hpure)

private def r2NoteOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def r2NoteOmega : NONote := ⟨ONote.oadd r2NoteOne.val 1 ONote.zero, by decide⟩
private def r2NoteOmegaPlus1 : NONote := ⟨ONote.oadd r2NoteOne.val 1 r2NoteOne.val, by decide⟩

private theorem r2NoteOne_repr : r2NoteOne.repr = 1 := by
  change (ONote.oadd ONote.zero 1 ONote.zero).repr = 1
  simp [ONote.repr]

private theorem r2NoteOmega_repr : r2NoteOmega.repr = ω := by
  change (ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero).repr = ω
  simp [ONote.repr]

private theorem r2NoteOmegaPlus1_repr : r2NoteOmegaPlus1.repr = ω + 1 := by
  change (ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1
    (ONote.oadd ONote.zero 1 ONote.zero)).repr = ω + 1
  simp [ONote.repr]

theorem kappaVal_one (hR : presents (· ≤ 2) false rows) : kappaVal rows 1 = 1 := by
  have h1 : (0 : O) + 1 < canonicalAnswer 2 := by simpa using one_lt_canonicalAnswer_two
  have h := kappaVal_succ hR h1
  simpa [lhVal_zero] using h

theorem lhVal_one : lhVal 1 = 1 := by
  have hR := RnWilken313.presents_rows
  have h1 : (1 : O) < canonicalAnswer 2 := one_lt_canonicalAnswer_two
  have hlh1 : IsLh (RnWilken313.rows 1) 1 (lhVal 1) := by
    simpa [kappaVal_one hR] using (kappaVal_spec hR h1).2.1
  have hlh2 : IsLh (RnWilken313.rows 1) 1 1 := by
    have h := pureR2_isLh_note hR r2NoteOne
    have heq : (R1Calculator.endpointNF r2NoteOne).val = r2NoteOne.val := by decide
    have hr : (R1Calculator.endpointNF r2NoteOne).repr = 1 := by
      change (R1Calculator.endpointNF r2NoteOne).val.repr = 1
      rw [heq]; exact r2NoteOne_repr
    rwa [r2NoteOne_repr, hr] at h
  exact le_antisymm (hlh2.2 hlh1.1) (hlh1.2 hlh2.1)

private theorem nat_lt_canonicalAnswer_two (n : ℕ) : (n : O) < canonicalAnswer 2 := by
  induction n with
  | zero => exact zero_lt_canonicalAnswer_two
  | succ k ih => simpa [Nat.cast_succ] using add_one_lt_canonicalAnswer_two ih

theorem lhVal_nat (n : ℕ) : lhVal (n : O) = (n : O) := by
  induction n with
  | zero => simpa using lhVal_zero
  | succ k ih =>
    rw [Nat.cast_succ, lhVal_add (nat_lt_canonicalAnswer_two k) one_lt_canonicalAnswer_two,
      ih, lhVal_one]

theorem kappaVal_nat (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    kappaVal rows (n : O) = (n : O) := by
  cases n with
  | zero => simpa using kappaVal_zero hR
  | succ k =>
    rw [Nat.cast_succ, kappaVal_succ hR (by simpa [Nat.cast_succ] using nat_lt_canonicalAnswer_two (k + 1)),
      lhVal_nat k]

private theorem omega_lt_canonicalAnswer_two : (ω : O) < canonicalAnswer 2 := by
  have hω : (ω : O) < ε₀ := r2NoteOmega_repr ▸ RnLowChains.note_repr_lt_epsilon r2NoteOmega.val
  exact lt_canonicalAnswer_of_le_eps0 hω.le

theorem kappaVal_omega (hR : presents (· ≤ 2) false rows) : kappaVal rows ω = ω := by
  haveI : Small.{0} (Set.Iio (ω : O)) := small_Iio _
  rw [kappaVal_limit hR Ordinal.isSuccLimit_omega0 omega_lt_canonicalAnswer_two]
  refine le_antisymm ?_ ?_
  · refine ciSup_le' fun ξ => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 ξ.2
    rw [hn, kappaVal_nat hR n]
    exact (Ordinal.natCast_lt_omega0 n).le
  · refine Ordinal.omega0_le.2 fun n => ?_
    have hlt : (n : O) < ω := Ordinal.natCast_lt_omega0 n
    have hle := le_ciSup (f := fun ξ : Set.Iio (ω : O) => kappaVal rows ξ.1)
      Ordinal.bddAbove_of_small ⟨(n : O), hlt⟩
    simpa [kappaVal_nat hR n] using hle

theorem lhVal_omega : lhVal ω = ω + 1 := by
  have hR := RnWilken313.presents_rows
  have hlh1 : IsLh (RnWilken313.rows 1) ω (lhVal ω) := by
    simpa [kappaVal_omega hR] using (kappaVal_spec hR omega_lt_canonicalAnswer_two).2.1
  have hlh2 : IsLh (RnWilken313.rows 1) ω (ω + 1) := by
    have h := pureR2_isLh_note hR r2NoteOmega
    have heq : (R1Calculator.endpointNF r2NoteOmega).val = r2NoteOmegaPlus1.val := by decide
    have hr : (R1Calculator.endpointNF r2NoteOmega).repr = ω + 1 := by
      change (R1Calculator.endpointNF r2NoteOmega).val.repr = ω + 1
      rw [heq]; exact r2NoteOmegaPlus1_repr
    rwa [r2NoteOmega_repr, hr] at h
  exact le_antisymm (hlh2.2 hlh1.1) (hlh1.2 hlh2.1)

theorem kappaVal_omega_succ (hR : presents (· ≤ 2) false rows) :
    kappaVal rows (ω + 1) = ω + 2 := by
  have h1 : (ω : O) + 1 < canonicalAnswer 2 := add_one_lt_canonicalAnswer_two omega_lt_canonicalAnswer_two
  rw [kappaVal_succ hR h1, lhVal_omega, add_assoc]
  norm_num

theorem lhVal_omega_succ : lhVal (ω + 1) = ω + 2 := by
  rw [lhVal_add omega_lt_canonicalAnswer_two one_lt_canonicalAnswer_two, lhVal_omega, lhVal_one, add_assoc]
  norm_num

/-! ### 4. `coreBound` `κ`-index and structural TFAE for `unmarkedOrderType = coreBound` -/

/-- Unconditionally, `coreBound` is the `(canonicalAnswer 2)`-th `≤₁`-minimal ordinal. -/
theorem isKappaIndex_coreBound (hR : presents (· ≤ 2) false rows) :
    IsKappaIndex (rows 1) coreBound (canonicalAnswer 2) := by
  refine ⟨coreBound_min1_of hR, ⟨?_⟩⟩
  refine (StrictMono.orderIsoOfSurjective
    (fun i : Set.Iio (canonicalAnswer 2) =>
      (⟨kappaVal rows i.1, (kappaVal_spec hR i.2).1, kappaVal_lt_coreBound hR i.2⟩ :
        {κ : O // Min1 (rows 1) κ ∧ κ < coreBound}))
    (fun a b hab => Subtype.mk_lt_mk.2 (kappaVal_strictMono hR hab b.2))
    (fun κ => ?_)).symm
  obtain ⟨H, hH, hκH⟩ := unmarkedMaxima_cofinal_coreBound κ.2.2
  rw [← canonicalRange_two_eq] at hH
  have hW : HardWall rows H := canonical_hardWall hR ⟨H, hH⟩
  obtain ⟨H', hH'⟩ := exists_isLh (laws hR) (closed hR) (boundedReach_of_wall_ge hW hκH)
  have hW' : HardWall rows H' := wall_of_isLh (laws hR) κ.2.1 hH'
  have hH'le : H' ≤ H := not_lt.1 fun hlt => hW κ.1 hκH H' hlt hH'.1
  have hH'mem : H' ∈ canonicalRange 2 :=
    (mem_canonicalRange_iff hR).2 ⟨hH'le.trans_lt (canonical_lt_coreBound ⟨H, hH⟩), hW'⟩
  let v : canonicalRange 2 := ⟨H', hH'mem⟩
  refine ⟨⟨valueIndex v, valueIndex_lt_answer v⟩, Subtype.ext ?_⟩
  change kappaVal rows (valueIndex v) = κ.1
  rw [kappaVal_eq_root_lhVal rows (valueIndex_lt_answer v), lhVal_valueIndex v]
  exact root_eq_of_isLh (laws hR) κ.2.1 hH'

/-- Exact 4-way characterization of the open problem `unmarkedOrderType = coreBound`
(Wilken's "`κ` has domain `1^∞`"). -/
theorem unmarkedOrderType_eq_coreBound_tfae (hR : presents (· ≤ 2) false rows) :
    List.TFAE
      [ unmarkedOrderType = coreBound
      , ∀ α < coreBound, α < canonicalAnswer 2
      , ∀ H ∈ unmarkedMaxima, ∃ H' ∈ unmarkedMaxima, H ≤ idxBelow H'
      , IsKappaIndex (rows 1) coreBound coreBound ] := by
  tfae_have 1 → 2 := by
    intro h α hα
    rwa [canonicalAnswer_two_eq_unmarkedOrderType, h]
  tfae_have 2 → 3 := by
    intro h H hH
    have hHlt : H < coreBound := canonical_lt_coreBound ⟨H, canonicalRange_two_eq.symm ▸ hH⟩
    have hHca : H < canonicalAnswer 2 := h H hHlt
    have hH1 : H + 1 < canonicalAnswer 2 := add_one_lt_canonicalAnswer_two hHca
    refine ⟨lhVal (H + 1), canonicalRange_two_eq ▸ lhVal_mem hH1, ?_⟩
    have hidx : idxBelow (lhVal (H + 1)) = H + 1 := by
      have heq := idxBelow_eq_valueIndex ⟨lhVal (H + 1), lhVal_mem hH1⟩
      rw [valueIndex_lhVal hH1] at heq
      exact heq
    rw [hidx]
    exact (lt_add_one H).le
  tfae_have 3 → 4 := by
    intro h
    have heq : canonicalAnswer 2 = coreBound := by
      refine le_antisymm (canonicalAnswer_two_eq_unmarkedOrderType ▸ unmarkedOrderType_le_coreBound) ?_
      refine le_of_forall_lt fun α hα => ?_
      obtain ⟨H, hH, hαH⟩ := unmarkedMaxima_cofinal_coreBound hα
      obtain ⟨H', hH', hHH'⟩ := h H hH
      have hidx : idxBelow H' = valueIndex ⟨H', canonicalRange_two_eq.symm ▸ hH'⟩ :=
        idxBelow_eq_valueIndex ⟨H', canonicalRange_two_eq.symm ▸ hH'⟩
      exact (hαH.trans hHH').trans_lt (hidx ▸ valueIndex_lt_answer _)
    have hcore := isKappaIndex_coreBound hR
    rwa [heq] at hcore
  tfae_have 4 → 1 := by
    intro h
    have heq := (isKappaIndex_coreBound hR).unique h
    rwa [canonicalAnswer_two_eq_unmarkedOrderType] at heq
  tfae_finish

end KappaRecursionR2

/-! ### 5. Complete pure-`R₁` `κ`/`lh` calibration (`presents (· ≤ 1) false rows`) & `R1Calculator` checks -/

section PureR1Calibration

/-- Every pure-`R₁` presentation has row 1 equal to `PureR1.R1`. -/
theorem pureR1_rows1_iff {rows : Rows} (hR : presents (· ≤ 1) false rows) (x y : O) :
    rows 1 x y ↔ R1Calculator.PureR1.R1 x y := by
  have hu := presents_unique hR RnFirstPairWitness.S1_presents y 1 (Or.inr le_rfl) x
  exact hu.trans (RnFirstPairWitness.S1_one x y)

/-- `Laws (rows 1)` holds for every pure-`R₁` presentation (from `presents`). -/
theorem pureR1_laws {rows : Rows} (hR : presents (· ≤ 1) false rows) : Laws (rows 1) :=
  ⟨fun a => (hR.2 1 Nat.one_pos le_rfl a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩,
   fun {a b} h => ((hR.2 1 Nat.one_pos le_rfl a b).1 h).1,
   fun {a b c} hab hbc => by
     have h1 := (hR.2 1 Nat.one_pos le_rfl a b).1 hab
     have h2 := (hR.2 1 Nat.one_pos le_rfl b c).1 hbc
     refine (hR.2 1 Nat.one_pos le_rfl a c).2 ⟨h1.1.trans h2.1, fun blocks hb n p hp v hv => ?_⟩
     exact (h1.2 blocks hb n p hp v hv).trans
       (h2.2 blocks hb n p hp v fun i hi => (hv i hi).trans_le h1.1),
   fun h hab hbc => Proofs.N61.rowOne_between hR le_rfl hab hbc h⟩

/-- `Closed (rows 1)` holds for every pure-`R₁` presentation (from `presents`). -/
theorem pureR1_closed {rows : Rows} (hR : presents (· ≤ 1) false rows) : Closed (rows 1) := by
  intro κ L hκL hcof
  refine (hR.2 1 Nat.one_pos le_rfl κ L).2 ⟨hκL, fun blocks hb n p hp v hv => ?_⟩
  match blocks, hb, hp with
  | [], _, _ => exact Iff.rfl
  | [k], _, hp =>
    constructor
    · rintro ⟨a, ha, hna⟩
      exact ⟨a, fun i => (ha i).trans_le hκL, hna⟩
    · rintro ⟨a, ha, hna⟩
      rcases hκL.eq_or_lt with heq | hlt
      · subst heq; exact ⟨a, ha, hna⟩
      · have hsup : Finset.univ.sup a < L :=
          (Finset.sup_lt_iff (bot_lt_of_lt hlt)).2 fun i _ => ha i
        obtain ⟨y, hy, -, hRy⟩ := hcof _ hsup
        have hy' := ((hR.2 1 Nat.one_pos le_rfl κ y).1 hRy).2 [k] (by simp) n p hp v hv
        exact hy'.2 ⟨a, fun i => (Finset.le_sup (Finset.mem_univ i)).trans_lt hy, hna⟩
  | _ :: _ :: _, hb, _ => exact absurd hb (by simp)

/-- In pure `R₁`, `ε₀ ≤₁ y` for every `y ≥ ε₀` (Carlson 2009 [9], Wilken 2021 §3: `ε₀ <₁ ∞`). -/
theorem pureR1_eps0_reaches {rows : Rows} (hR : presents (· ≤ 1) false rows) {y : O}
    (hy : (ε₀ : O) ≤ y) : rows 1 ε₀ y :=
  (pureR1_rows1_iff hR ε₀ y).2 (RnFirstPairWitness.epsilon_reaches hy)

/-- In pure `R₁`, `ε₀` is `≤₁`-minimal. -/
theorem pureR1_min1_eps0 {rows : Rows} (hR : presents (· ≤ 1) false rows) :
    Min1 (rows 1) (ε₀ : O) :=
  fun _ hu h => RnEpsilonLowerBound.no_pureR1_predecessor_epsilon hu ((pureR1_rows1_iff hR _ _).1 h)

/-- In pure `R₁`, `ε₀` is the greatest `≤₁`-minimal ordinal. -/
theorem pureR1_isGreatest_min1 {rows : Rows} (hR : presents (· ≤ 1) false rows) :
    IsGreatest {κ : O | Min1 (rows 1) κ} (ε₀ : O) := by
  refine ⟨pureR1_min1_eps0 hR, fun κ hκ => not_lt.1 fun hlt => ?_⟩
  exact hκ ε₀ hlt (pureR1_eps0_reaches hR hlt.le)

/-- In pure `R₁`, `root (rows 1) x = ε₀ ↔ ε₀ ≤ x`. -/
theorem pureR1_root_eq_eps0_iff {rows : Rows} (hR : presents (· ≤ 1) false rows) (x : O) :
    root (rows 1) x = ε₀ ↔ (ε₀ : O) ≤ x := by
  constructor
  · intro h
    rw [← h]
    exact root_le (pureR1_laws hR) x
  · intro hx
    have hle : root (rows 1) x ≤ ε₀ :=
      (pureR1_isGreatest_min1 hR).2 (root_min (pureR1_laws hR) x)
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have hmem : rows 1 (root (rows 1) x) x := root_mem (pureR1_laws hR) x
    have h1 : rows 1 (root (rows 1) x) ε₀ :=
      (pureR1_laws hR).between hmem hlt.le hx
    exact pureR1_min1_eps0 hR (root (rows 1) x) hlt h1

/-- In pure `R₁`, every normal notation `a : NONote` has `IsLh (rows 1) a.repr (endpointNF a).repr`. -/
theorem pureR1_isLh_note {rows : Rows} (hR : presents (· ≤ 1) false rows) (a : NONote) :
    IsLh (rows 1) a.repr (R1Calculator.endpointNF a).repr := by
  have hg := R1Calculator.PureR1.endpoint_isGreatest a
  refine ⟨(pureR1_rows1_iff hR _ _).2 hg.1, fun y hy => hg.2 ((pureR1_rows1_iff hR _ _).1 hy)⟩

/-- In pure `R₁`, every `x < ε₀` has bounded `≤₁`-reach. -/
theorem pureR1_boundedReach_of_lt_eps0 {rows : Rows} (hR : presents (· ≤ 1) false rows)
    {x : O} (hx : x < ε₀) : BoundedReach (rows 1) x := by
  obtain ⟨a, ha⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hx
  rw [← ha]
  exact (pureR1_isLh_note hR a).boundedReach (pureR1_laws hR)

/-- In pure `R₁`, `root (rows 1) x` has bounded reach iff `x < ε₀`. -/
theorem pureR1_boundedReach_root_iff {rows : Rows} (hR : presents (· ≤ 1) false rows) (x : O) :
    BoundedReach (rows 1) (root (rows 1) x) ↔ x < ε₀ := by
  constructor
  · intro ⟨B, hB⟩
    by_contra hge
    have hx : (ε₀ : O) ≤ x := not_lt.1 hge
    rw [(pureR1_root_eq_eps0_iff hR x).2 hx] at hB
    exact hB.2 (pureR1_eps0_reaches hR hB.1.le)
  · intro hx
    exact pureR1_boundedReach_of_lt_eps0 hR ((root_le (pureR1_laws hR) x).trans_lt hx)

/-- In pure `R₁`, every `≤₁`-wall lies strictly below `ε₀`. -/
theorem pureR1_wall_lt_eps0 {rows : Rows} (hR : presents (· ≤ 1) false rows)
    {H : O} (hW : Wall (rows 1) H) : H < ε₀ := by
  by_contra hge
  have hεH : (ε₀ : O) ≤ H := not_lt.1 hge
  exact hW ε₀ hεH (H + 1) (lt_add_one H)
    (pureR1_eps0_reaches hR (hεH.trans (lt_add_one H).le))

/-- In pure `R₁`, `ε₀` has `κ`-index `ε₀` (`dom(κ) = ε₀ + 1`, `κ_{ε₀} = ε₀`,
matching Carlson 2009 [9] and Wilken 2021 §3 lines 1143–1151). -/
theorem pureR1_isKappaIndex_eps0 {rows : Rows} (hR : presents (· ≤ 1) false rows) :
    IsKappaIndex (rows 1) (ε₀ : O) ε₀ := by
  refine ⟨pureR1_min1_eps0 hR, ?_⟩
  have h2 := RnWilkenLandmarks.eps_isKappaIndex RnWilken313.presents_rows
  obtain ⟨e2⟩ := h2.2
  have hmin_iff : ∀ {κ : O}, κ < ε₀ →
      (Min1 (rows 1) κ ↔ Min1 (RnWilken313.rows 1) κ) := by
    intro κ hκ
    have hκP : κ ≤ RnSerialCalibration.P := hκ.le.trans RnIndexCalibration.eps_lt_P.le
    constructor
    · intro hm u hu hr
      exact hm u hu ((pureR1_rows1_iff hR u κ).2
        ((RnSerialCalibration.agree_P RnWilken313.presents_rows hκP).1 hr))
    · intro hm u hu hr
      exact hm u hu ((RnSerialCalibration.agree_P RnWilken313.presents_rows hκP).2
        ((pureR1_rows1_iff hR u κ).1 hr))
  let e1 : {κ : O // Min1 (rows 1) κ ∧ κ < ε₀} ≃o
      {κ : O // Min1 (RnWilken313.rows 1) κ ∧ κ < ε₀} :=
    { toFun := fun x => ⟨x.1, (hmin_iff x.2.2).1 x.2.1, x.2.2⟩
      invFun := fun x => ⟨x.1, (hmin_iff x.2.2).2 x.2.1, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨e1.trans e2⟩

/-- Complete pure-`R₁` component partition: every `x < ε₀` belongs to a unique closed
`≤₁`-component `[κ, lh(κ)]` with `lh(κ) < ε₀`, and every `x ≥ ε₀` has `root (rows 1) x = ε₀`. -/
theorem pureR1_component_partition {rows : Rows} (hR : presents (· ≤ 1) false rows) (x : O) :
    (x < ε₀ ∧ ∃! p : O × O, Min1 (rows 1) p.1 ∧ IsLh (rows 1) p.1 p.2 ∧
        p.1 ≤ x ∧ x ≤ p.2 ∧ p.2 < ε₀) ∨
    ((ε₀ : O) ≤ x ∧ root (rows 1) x = ε₀) := by
  rcases lt_or_ge x ε₀ with hx | hx
  · left
    refine ⟨hx, ?_⟩
    obtain ⟨p, ⟨h1, h2, h3, h4⟩, huniq⟩ :=
      existsUnique_component_of_bounded (pureR1_laws hR) (pureR1_closed hR)
        ((pureR1_boundedReach_root_iff hR x).2 hx)
    have hlt : p.2 < ε₀ := pureR1_wall_lt_eps0 hR (wall_of_isLh (pureR1_laws hR) h1 h2)
    exact ⟨p, ⟨h1, h2, h3, h4, hlt⟩, fun q ⟨hq1, hq2, hq3, hq4, _⟩ => huniq q ⟨hq1, hq2, hq3, hq4⟩⟩
  · right
    exact ⟨hx, (pureR1_root_eq_eps0_iff hR x).2 hx⟩

/-! #### `R1Calculator` decidable checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def noteZero : NONote := ⟨ONote.zero, by decide⟩
private def noteOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def noteTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def noteOmega : NONote := ⟨ONote.oadd noteOne.val 1 ONote.zero, by decide⟩
private def noteOmegaPlus1 : NONote := ⟨ONote.oadd noteOne.val 1 noteOne.val, by decide⟩
private def noteOmegaPlus2 : NONote := ⟨ONote.oadd noteOne.val 1 noteTwo.val, by decide⟩
private def noteOmegaSq : NONote := ⟨ONote.oadd noteTwo.val 1 ONote.zero, by decide⟩
private def noteOmegaSqPlus2 : NONote := ⟨ONote.oadd noteTwo.val 1 noteTwo.val, by decide⟩
private def noteOmegaPowOmega : NONote := ⟨ONote.oadd noteOmega.val 1 ONote.zero, by decide⟩
private def noteOmegaPowOmegaEnd : NONote := ⟨ONote.oadd noteOmega.val 1 noteOmegaPlus1.val, by decide⟩

theorem r1calc_endpoint_zero : endpoint noteZero.val = noteZero.val := by decide
theorem r1calc_endpoint_one : endpoint noteOne.val = noteOne.val := by decide
theorem r1calc_endpoint_two : endpoint noteTwo.val = noteTwo.val := by decide
theorem r1calc_interval_zero_one : intervalCheck noteZero noteOne = false := by decide
theorem r1calc_interval_one_two : intervalCheck noteOne noteTwo = false := by decide
theorem r1calc_endpoint_omega : endpoint noteOmega.val = noteOmegaPlus1.val := by decide
theorem r1calc_interval_omega_omegaPlus1 : intervalCheck noteOmega noteOmegaPlus1 = true := by decide
theorem r1calc_interval_omega_omegaPlus2 : intervalCheck noteOmega noteOmegaPlus2 = false := by decide
theorem r1calc_endpoint_omegaPlus1 : endpoint noteOmegaPlus1.val = noteOmegaPlus1.val := by decide
theorem r1calc_endpoint_omegaPlus2 : endpoint noteOmegaPlus2.val = noteOmegaPlus2.val := by decide
theorem r1calc_endpoint_omegaSq : endpoint noteOmegaSq.val = noteOmegaSqPlus2.val := by decide
theorem r1calc_endpoint_omegaPowOmega : endpoint noteOmegaPowOmega.val = noteOmegaPowOmegaEnd.val := by decide

end R1CalculatorChecks

end PureR1Calibration

end LogicUnity.CrossRepo.RnKappaRecursion

#print axioms LogicUnity.CrossRepo.RnKappaRecursion.component_mem_iff
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.component_disjoint
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.existsUnique_component_of_bounded
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.min1_zero
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.min1_succ_of_wall
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.isLeast_min1_gt_wall
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_spec
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_strictMono
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.lhVal_strictMono
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.le_kappaVal
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_zero
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.lhVal_zero
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_succ
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_limit
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.iSup_lhVal_eq_kappaVal_limit
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.iSup_lhVal_eq_coreBound
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.iSup_kappaVal_eq_coreBound
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_eps0
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.lhVal_eps0
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.min1_add_iff_of_hardWall
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.isLh_add_iff_of_hardWall
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.root_add_of_hardWall
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.lhVal_add
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_add
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR2_isLh_note
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_nat
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.lhVal_nat
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_omega
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.lhVal_omega
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_omega_succ
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.lhVal_omega_succ
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.isKappaIndex_coreBound
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.unmarkedOrderType_eq_coreBound_tfae
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_rows1_iff
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_laws
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_closed
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_eps0_reaches
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_min1_eps0
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_isGreatest_min1
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_root_eq_eps0_iff
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_isLh_note
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_boundedReach_root_iff
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_wall_lt_eps0
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_isKappaIndex_eps0
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.pureR1_component_partition
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.r1calc_endpoint_zero
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.r1calc_endpoint_one
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.r1calc_endpoint_omega
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.r1calc_endpoint_omegaPlus1
