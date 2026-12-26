-- Origin: logic-unity, module LogicUnity.CrossRepo.RnKappaRecursion; 340 of 912 lines, cut by cut.py.
-- Author: Gemini Web (note A-R1102, which presents the file).
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
import LogicUnity.CrossRepo.RnWilkenLandmarks

/-! # RnKappaRecursion

44 of the 97 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnKappaRecursion:
`component_mem_iff`, `min1_succ_of_wall`, `canonIso`, `lhVal`, `kappaVal`, `lhVal_mem`, `lhVal_lt_coreBound`,
`lhVal_valueIndex`, `kappaVal_eq_root_lhVal`, `kappaVal_spec`, `kappaVal_lt_coreBound`, `lhVal_strictMono`,
`kappaVal_strictMono`, `lhVal_lt_kappaVal_of_lt`, `kappaVal_le_lhVal`, `le_kappaVal`,
`zero_lt_canonicalAnswer_two`, `lhVal_zero`, `kappaVal_zero`, `kappaVal_succ` and 11 more.
-/

namespace LogicUnity.CrossRepo.RnKappaRecursion

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61

open Order (IsSuccLimit)

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall shift_row hardWall_zero)

open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

open LogicUnity.CrossRepo.RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedMaxima unmarkedOrderType unmarkedMaxima_cofinal_coreBound)

open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws (canonicalAnswer_two_eq_unmarkedOrderType canonicalAnswer_two_add_indecomp zero_mem_canonicalRange addRange valueIndex_add)

open LogicUnity.CrossRepo.RnKappaIndex

open scoped Ordinal

private abbrev O := Ordinal.{0}

section AbstractComponents

variable {R : O → O → Prop}

/-- The `≤₁`-component of a `≤₁`-minimal `κ` with `H = lh(κ)` is the closed interval `[κ, H]`. -/
theorem component_mem_iff (L : Laws R) {κ H : O} (h : IsLh R κ H) (y : O) :
    R κ y ↔ κ ≤ y ∧ y ≤ H :=
  ⟨fun hy => ⟨L.le hy, h.2 hy⟩, fun ⟨h1, h2⟩ => L.between h.1 h1 h2⟩

/-- Distinct `≤₁`-components are strictly disjoint: `κ₁ < κ₂` implies `lh(κ₁) < κ₂`. -/
theorem component_disjoint (L : Laws R) {κ₁ κ₂ H₁ : O} (hκ₂ : Min1 R κ₂)
    (h₁ : IsLh R κ₁ H₁) (hlt : κ₁ < κ₂) : H₁ < κ₂ := by
  by_contra hle
  exact hκ₂ κ₁ hlt (L.between h₁.1 hlt.le (not_lt.1 hle))

/-- The successor of any wall is `≤₁`-minimal. -/
theorem min1_succ_of_wall {H : O} (hW : Wall R H) : Min1 R (H + 1) := by
  intro u hu hru
  have huH : u ≤ H := by
    rw [← Order.succ_eq_add_one] at hu
    exact Order.le_of_lt_succ hu
  exact hW u huH (H + 1) (lt_add_one H) hru

end AbstractComponents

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

private theorem r2NoteOne_repr : r2NoteOne.repr = 1 := by
  change (ONote.oadd ONote.zero 1 ONote.zero).repr = 1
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

end KappaRecursionR2

section PureR1Calibration

/-- Every pure-`R₁` presentation has row 1 equal to `PureR1.R1`. -/
theorem pureR1_rows1_iff {rows : Rows} (hR : presents (· ≤ 1) false rows) (x y : O) :
    rows 1 x y ↔ R1Calculator.PureR1.R1 x y := by
  have hu := presents_unique hR RnFirstPairWitness.S1_presents y 1 (Or.inr le_rfl) x
  exact hu.trans (RnFirstPairWitness.S1_one x y)

/-- In pure `R₁`, `ε₀ ≤₁ y` for every `y ≥ ε₀` (Carlson 2009 [9], Wilken 2021 §3: `ε₀ <₁ ∞`). -/
theorem pureR1_eps0_reaches {rows : Rows} (hR : presents (· ≤ 1) false rows) {y : O}
    (hy : (ε₀ : O) ≤ y) : rows 1 ε₀ y :=
  (pureR1_rows1_iff hR ε₀ y).2 (RnFirstPairWitness.epsilon_reaches hy)

end PureR1Calibration

end LogicUnity.CrossRepo.RnKappaRecursion
