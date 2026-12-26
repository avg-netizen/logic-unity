-- Origin: logic-unity, module LogicUnity.CrossRepo.RnBeyondCore; 351 of 546 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.R3CoreAgreement
import LogicUnity.CrossRepo.RnAnFamilyLaws
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
import LogicUnity.CrossRepo.RnNuCopies
import LogicUnity.CrossRepo.RnNuShift
import LogicUnity.CrossRepo.RnSigmaOmegaBound
import LogicUnity.CrossRepo.RnSigmaOmegaOmega

/-! # RnBeyondCore

17 of the 27 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnBeyondCore:
`coreBound_pos`, `coreBound_min1_of`, `rows2_trans`, `coreBound_rowOne_all`,
`coreBound_mul_omega_lt_third_source`.
-/

namespace LogicUnity.CrossRepo.RnBeyondCore

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open Alexander313.Carlson (coreBound)

open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection PreservesPattern)

open LogicUnity.CrossRepo.R3FirstReduct

open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents third_source_ge_of_pureR2)

open LogicUnity.CrossRepo.R3CoreAgreement (coreBound_min1 coreBound_lt_of_cofinal_rowTwo)

open LogicUnity.CrossRepo.RnKappaIndex (Min1 BoundedReach rows1_congr mem_canonicalRange_iff canonicalRange_two_eq)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1 hardWall_zero shift_row)

open LogicUnity.CrossRepo.RnAnFamily (rows1_between)

open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedMaxima unmarkedMaxima_cofinal_coreBound add_lt_coreBound_of_hardWall)

open LogicUnity.CrossRepo.RnNu (Match Clean preserve shift two_between)

open scoped Ordinal

variable {rows : Rows}

theorem coreBound_pos : (0 : Ord) < coreBound :=
  RnKappaIndex.canonical_lt_coreBound ⟨0, RnCanonicalOrderTypeLaws.zero_mem_canonicalRange⟩

theorem coreBound_min1_of (hR : presents (· ≤ 2) false rows) : Min1 (rows 1) coreBound :=
  fun u hu h => coreBound_min1 u hu ((rows1_congr hR S2_presents u coreBound).1 h)

theorem rows2_trans (hR : presents (· ≤ 2) false rows) {a b c : Ord}
    (hab : rows 2 a b) (hbc : rows 2 b c) : rows 2 a c := by
  rw [(RnWilken313.agree hR).2] at hab hbc ⊢
  exact Alexander313.Wilken.PureRelations.R2_trans hab hbc

theorem hardWall_add_one (hR : presents (· ≤ 2) false rows) {H : Ord} (hH : HardWall rows H) :
    HardWall rows (H + 1) := by
  intro u hu y hy hr
  rcases hu.eq_or_lt with rfl | hlt
  · exact RnSerialCalibration.not_rows1_succ hR hy hr
  · exact hH u (Order.lt_add_one_iff.1 hlt) y ((lt_add_one H).trans hy) hr

/-- Every finite subset of `Ord` has an exact `(≤, ≤₁, ≤₂)`-isomorphic copy strictly below
`coreBound` in every pure-`R₂` presentation. -/
theorem finset_copy_in_core (hR : presents (· ≤ 2) false rows) (F : Finset Ord) :
    ∃ g : Ord → Ord, (∀ x ∈ F, g x < coreBound) ∧
      ∀ x ∈ F, ∀ y ∈ F, x < y → Match rows x y (g x) (g y) := by
  let m := F.card
  let e : Fin m ≃o F := F.orderIsoOfFin rfl
  let U : Finset ℚ := Finset.univ.image (fun i : Fin m => (i.val : ℚ))
  let toOrd : ℚ → Ord := fun q =>
    if hq : ∃ i : Fin m, (i.val : ℚ) = q then (e (Classical.choose hq)).1 else 0
  have toOrd_eq : ∀ i : Fin m, toOrd (i.val : ℚ) = (e i).1 := fun i => by
    have hq : ∃ j : Fin m, (j.val : ℚ) = (i.val : ℚ) := ⟨i, rfl⟩
    simp only [toOrd, dif_pos hq]
    have hval : (Classical.choose hq).val = i.val := by
      exact_mod_cast Classical.choose_spec hq
    exact congrArg Subtype.val (congrArg e (Fin.ext hval))
  have toOrd_lt : ∀ x ∈ U, ∀ y ∈ U, (toOrd x < toOrd y ↔ x < y) := by
    intro x hx y hy
    rcases Finset.mem_image.1 hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨j, -, rfl⟩
    rw [toOrd_eq i, toOrd_eq j]
    constructor
    · intro hlt
      have hij : i < j := e.lt_iff_lt.1 (Subtype.mk_lt_mk.2 hlt)
      exact_mod_cast hij
    · intro hlt
      have hij : i < j := by exact_mod_cast hlt
      exact Subtype.mk_lt_mk.1 (e.lt_iff_lt.2 hij)
  have toOrd_le : ∀ x ∈ U, ∀ y ∈ U, (toOrd x ≤ toOrd y ↔ x ≤ y) := by
    intro x hx y hy
    rw [← not_lt, ← not_lt, toOrd_lt y hy x hx]
  let P : Alexander313.Carlson.Str ℚ :=
    { U := U
      r₁ := fun x y => rows 1 (toOrd x) (toOrd y)
      r₂ := fun x y => rows 2 (toOrd x) (toOrd y) }
  have hP : P.IsPattern :=
    { le₁ := fun x hx y hy h1 => (toOrd_le x hx y hy).1 (rows_le hR (by decide) h1)
      sub₂ := fun _ _ _ _ h2 => rows2_rows1 hR h2
      refl₁ := fun _ _ => rows_refl hR one_pos (by decide) _
      refl₂ := fun _ _ => rows_refl hR two_pos le_rfl _
      trans₁ := fun _ _ _ _ _ _ h1 h2 => RnKappaIndex.rows1_trans hR h1 h2
      trans₂ := fun _ _ _ _ _ _ h1 h2 => rows2_trans hR h1 h2
      convex₁ := fun x hx y hy z hz hxy hyz h1 =>
        rows1_between hR ((toOrd_le x hx y hy).2 hxy) ((toOrd_le y hy z hz).2 hyz) h1
      respect₂ := fun x hx y hy z hz hxy hyz h2 h1 =>
        two_between hR ((toOrd_le x hx y hy).2 hxy) ((toOrd_le y hy z hz).2 hyz) h1 h2 }
  obtain ⟨h, hiso, hlt, -⟩ := Alexander313.Carlson.exists_minimal_copy_in_core P hP
  let g : Ord → Ord := fun x =>
    if hx : x ∈ F then h ((e.symm ⟨x, hx⟩).val : ℚ) else 0
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    simp only [g, dif_pos hx]
    exact hlt _ (Finset.mem_image.2 ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
  · intro x hx y hy hxy
    simp only [g, dif_pos hx, dif_pos hy]
    set i := e.symm ⟨x, hx⟩
    set j := e.symm ⟨y, hy⟩
    have hiU : (i.val : ℚ) ∈ P.U := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    have hjU : (j.val : ℚ) ∈ P.U := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
    have hij : (i.val : ℚ) < (j.val : ℚ) := by
      have : i < j := e.symm.lt_iff_lt.2 (Subtype.mk_lt_mk.2 hxy)
      exact_mod_cast this
    have hlt_gh : h (i.val : ℚ) < h (j.val : ℚ) := hiso.2.1 _ hiU _ hjU hij
    have hrel := hiso.2.2 _ hiU _ hjU
    have hx_eq : toOrd (i.val : ℚ) = x := by
      rw [toOrd_eq i]; exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hy_eq : toOrd (j.val : ℚ) = y := by
      rw [toOrd_eq j]; exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    have hag := RnCoreConverse313.agreement (h (i.val : ℚ)) (h (j.val : ℚ)) (hlt _ hjU)
    have hr1 : rows 1 (h (i.val : ℚ)) (h (j.val : ℚ)) ↔
        Alexander313.Carlson.R1 (h (i.val : ℚ)) (h (j.val : ℚ)) := by
      rw [(RnWilken313.agree hR).1]; exact hag.1
    have hr2 : rows 2 (h (i.val : ℚ)) (h (j.val : ℚ)) ↔
        Alexander313.Carlson.R2 (h (i.val : ℚ)) (h (j.val : ℚ)) := by
      rw [(RnWilken313.agree hR).2]; exact hag.2
    refine ⟨hlt_gh, ?_, ?_⟩
    · rw [hr1]
      simpa [Alexander313.Carlson.Str.ofOrdinals, P, hx_eq, hy_eq] using hrel.1.symm
    · rw [hr2]
      simpa [Alexander313.Carlson.Str.ofOrdinals, P, hx_eq, hy_eq] using hrel.2.symm

/-- **Wilken 2021 Remark 3.38 (`υ₁ <₁ ∞`):** in every pure-`R₂` presentation, `coreBound`
reaches every ordinal `y ≥ coreBound` in row one. -/
theorem coreBound_rowOne_all (hR : presents (· ≤ 2) false rows) {y : Ord} (hy : coreBound ≤ y) :
    rows 1 coreBound y := by
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
  refine ⟨hy, fun F _ => ?_⟩
  let Flow := F.filter (fun x => x < coreBound)
  let Fhi := F.filter (fun x => coreBound ≤ x)
  have hlow_bound : ∃ H : Ord, H ∈ unmarkedMaxima ∧ ∀ x ∈ Flow, x ≤ H := by
    by_cases hne : Flow.Nonempty
    · let m := Flow.max' hne
      have hm : m < coreBound := (Finset.mem_filter.1 (Finset.max'_mem Flow hne)).2
      obtain ⟨H, hHmem, hmH⟩ := unmarkedMaxima_cofinal_coreBound hm
      exact ⟨H, hHmem, fun x hx => (Finset.le_max' Flow x hx).trans hmH⟩
    · refine ⟨0, ?_, fun x hx => absurd ⟨x, hx⟩ hne⟩
      rw [RnCanonicalOrderTypeLaws.unmarkedMaxima_eq_canonicalRange]
      exact RnCanonicalOrderTypeLaws.zero_mem_canonicalRange
  obtain ⟨H, hHmem, hHge⟩ := hlow_bound
  have hH_wall : HardWall rows H := by
    rw [← canonicalRange_two_eq] at hHmem
    exact ((mem_canonicalRange_iff hR).1 hHmem).2
  have hH1_mem : H + 1 ∈ unmarkedMaxima := by
    rw [← canonicalRange_two_eq] at hHmem ⊢
    have hHlt : H < coreBound := ((mem_canonicalRange_iff hR).1 hHmem).1
    have h1lt : (1 : Ord) < coreBound := by
      have h1e : (1 : Ord) < ε_ (ω ^ ω) :=
        (by simp : (1 : Ord) < ω).trans (omega0_lt_epsilon (ω ^ ω))
      have hec : ε_ (ω ^ ω) < coreBound :=
        ((RnSigmaOmegaOmega.epsilon_omega_omega_le_sigma S2_presents).trans_lt
          (RnSigmaOmegaBound.iterationSup_lt_sOmegaValue S2_presents)).trans
          (RnKappaIndex.canonical_lt_coreBound
            ⟨RnSigmaOmegaBound.sOmegaValue,
              ⟨RnSigmaOmegaBound.sOmegaCode, RnSigmaOmegaBound.sOmegaCode_pattern, rfl⟩⟩)
      exact h1e.trans hec
    refine (mem_canonicalRange_iff hR).2 ⟨?_, hardWall_add_one hR hH_wall⟩
    rw [canonicalRange_two_eq] at hHmem
    exact add_lt_coreBound_of_hardWall hHmem h1lt
  have hH1_wall : HardWall rows (H + 1) := hardWall_add_one hR hH_wall
  obtain ⟨g, hg_lt, hg_match⟩ := finset_copy_in_core hR Fhi
  let f : Ord → Ord := fun x => if x < coreBound then x else (H + 1) + g x
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxc : x < coreBound
    · simp only [f, if_pos hxc]; exact hxc
    · simp only [f, if_neg hxc]
      have hxhi : x ∈ Fhi := Finset.mem_filter.2 ⟨hx, not_lt.1 hxc⟩
      exact add_lt_coreBound_of_hardWall hH1_mem (hg_lt x hxhi)
  · intro x _ hxc
    simp only [f, if_pos hxc]
  · apply preserve hR
    intro a ha b hb hab
    by_cases hac : a < coreBound <;> by_cases hbc : b < coreBound
    · simp only [f, if_pos hac, if_pos hbc]
      exact ⟨hab, Iff.rfl, Iff.rfl⟩
    · simp only [f, if_pos hac, if_neg hbc]
      have haH : a ≤ H := hHge a (Finset.mem_filter.2 ⟨ha, hac⟩)
      have hlt : a < (H + 1) + g b := (haH.trans_lt (lt_add_one H)).trans_le le_self_add
      have hna1 : ¬ rows 1 a b := fun hr =>
        coreBound_min1_of hR a hac (rows1_between hR hac.le (not_lt.1 hbc) hr)
      have hnb1 : ¬ rows 1 a ((H + 1) + g b) := fun hr =>
        hH_wall a haH _ ((lt_add_one H).trans_le le_self_add) hr
      exact ⟨hlt, iff_of_false hnb1 hna1,
        iff_of_false (fun hr => hnb1 (rows2_rows1 hR hr)) (fun hr => hna1 (rows2_rows1 hR hr))⟩
    · exact absurd (hab.trans hbc) hac
    · simp only [f, if_neg hac, if_neg hbc]
      have hahi : a ∈ Fhi := Finset.mem_filter.2 ⟨ha, not_lt.1 hac⟩
      have hbhi : b ∈ Fhi := Finset.mem_filter.2 ⟨hb, not_lt.1 hbc⟩
      have hm := hg_match a hahi b hbhi hab
      refine ⟨(add_lt_add_iff_left (H + 1)).2 hm.1, ?_, ?_⟩
      · rw [shift_row hR hH1_wall (Or.inl rfl) hm.1.le]; exact hm.2.1
      · rw [shift_row hR hH1_wall (Or.inr rfl) hm.1.le]; exact hm.2.2

/-- **Wilken 2021 Theorem 1.8(2):** `coreBound` (`υ₁`) has no proper `<₂`-successor. -/
theorem not_rowTwo_from_coreBound (hR : presents (· ≤ 2) false rows) {y : Ord}
    (hy : coreBound < y) : ¬ rows 2 coreBound y := by
  intro h2
  obtain ⟨r, hrc, -, hr1⟩ :=
    strict_higher_incoming_rowOne hR (by decide) (show 2 ≤ 2 by decide) (by decide) hy h2
      0 coreBound_pos
  exact coreBound_min1_of hR r hrc hr1

/-- `Clean rows coreBound y` holds for every ordinal `y`. -/
theorem clean_coreBound (hR : presents (· ≤ 2) false rows) (y : Ord) :
    Clean rows coreBound y := by
  intro u hu z hz _
  rcases hu.lt_or_eq with hlt | rfl
  · have hna : ¬ rows 1 u coreBound := coreBound_min1_of hR u hlt
    have hnb : ¬ rows 1 u z := fun hr => hna (rows1_between hR hlt.le hz.le hr)
    exact ⟨iff_of_false hnb hna, fun hr => hnb (rows2_rows1 hR hr)⟩
  · exact ⟨iff_of_true (coreBound_rowOne_all hR hz.le) (rows_refl hR one_pos (by decide) _),
      not_rowTwo_from_coreBound hR hz⟩

/-- **Global `coreBound`-translation isomorphism:** for all `0 < a ≤ b` in `Ord`, adding
`coreBound` on the left preserves and reflects both `≤₁` and `≤₂`. -/
theorem coreBound_shift (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (coreBound + a) (coreBound + b) ↔ rows 1 a b) ∧
    (rows 2 (coreBound + a) (coreBound + b) ↔ rows 2 a b) :=
  shift hR (clean_coreBound hR (coreBound + b)) ha hab le_rfl

/-- Iterated `coreBound`-translation isomorphism for every `n : ℕ` and all `0 < a ≤ b`. -/
theorem coreBound_shift_nat (hR : presents (· ≤ 2) false rows) :
    ∀ (n : ℕ) {a b : Ord}, 0 < a → a ≤ b →
      (rows 1 (coreBound * (n : Ord) + a) (coreBound * (n : Ord) + b) ↔ rows 1 a b) ∧
      (rows 2 (coreBound * (n : Ord) + a) (coreBound * (n : Ord) + b) ↔ rows 2 a b)
  | 0, a, b, _, _ => by simp
  | n + 1, a, b, ha, hab => by
    have hmul : coreBound * ((n + 1 : ℕ) : Ord) = coreBound * (n : Ord) + coreBound := by
      rw [Nat.cast_succ, mul_add_one]
    rw [hmul, add_assoc, add_assoc]
    have hca : 0 < coreBound + a := coreBound_pos.trans_le le_self_add
    have hcab : coreBound + a ≤ coreBound + b := (add_le_add_iff_left coreBound).2 hab
    have h1 := coreBound_shift_nat hR n hca hcab
    have h2 := coreBound_shift hR ha hab
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- No positive finite multiple `coreBound * n` (`n ≥ 1`) has a proper `<₂`-successor. -/
theorem coreBound_mul_nat_not_rowTwo (hR : presents (· ≤ 2) false rows) {n : ℕ} (hn : 0 < n)
    {y : Ord} (hy : coreBound * (n : Ord) < y) :
    ¬ rows 2 (coreBound * (n : Ord)) y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hmul : coreBound * ((m + 1 : ℕ) : Ord) = coreBound * (m : Ord) + coreBound := by
    rw [Nat.cast_succ, mul_add_one]
  let b := y - coreBound * (m : Ord)
  have hle : coreBound * (m : Ord) ≤ y :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ m) zero_le).trans hy.le
  have hb_eq : coreBound * (m : Ord) + b = y := Ordinal.add_sub_cancel_of_le hle
  have hcb : coreBound < b := by
    rw [← add_lt_add_iff_left (coreBound * (m : Ord)), hb_eq, ← hmul]; exact hy
  rw [hmul, ← hb_eq]
  intro h2
  exact not_rowTwo_from_coreBound hR hcb ((coreBound_shift_nat hR m coreBound_pos hcb.le).2.1 h2)

private theorem coreBound_mul_nat_add_eq {k : ℕ} {y : Ord} (hy : coreBound * ω ≤ y) :
    coreBound * (k : Ord) + y = y := by
  have h1 : coreBound * (k : Ord) + coreBound * ω = coreBound * ω := by
    rw [← mul_add, Ordinal.natCast_add_omega0]
  have h2 := Ordinal.add_sub_cancel_of_le hy
  rw [← h2, ← add_assoc, h1]

theorem exists_nat_block_of_lt_mul_omega {x : Ord} (hx : x < coreBound * ω) :
    ∃ k : ℕ, coreBound * (k : Ord) ≤ x ∧ x < coreBound * ((k + 1 : ℕ) : Ord) := by
  have hmul : coreBound * ω = ⨆ n : ℕ, coreBound * (n : Ord) := by
    simp
  have hex : ∃ n : ℕ, x < coreBound * (n : Ord) := by
    rw [hmul, Ordinal.lt_iSup_iff] at hx
    exact hx
  let n := Nat.find hex
  have hn : x < coreBound * (n : Ord) := Nat.find_spec hex
  have hn0 : 0 < n := by
    by_contra h0
    have heq : n = 0 := by omega
    rw [heq] at hn
    simp at hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  refine ⟨k, not_lt.1 (Nat.find_min hex (by omega)), by simpa [hk] using hn⟩

/-- **No `<₂`-edge crosses `coreBound * ω`:** for every `x < coreBound * ω` and every
`y ≥ coreBound * ω`, `¬ rows 2 x y`. -/
theorem no_rowTwo_crossing_coreBound_mul_omega (hR : presents (· ≤ 2) false rows)
    {x y : Ord} (hx : x < coreBound * ω) (hy : coreBound * ω ≤ y) :
    ¬ rows 2 x y := by
  obtain ⟨k, hkx, hxk⟩ := exists_nat_block_of_lt_mul_omega hx
  let a := x - coreBound * (k : Ord)
  have hxa : coreBound * (k : Ord) + a = x := Ordinal.add_sub_cancel_of_le hkx
  have hac : a < coreBound := by
    rw [← add_lt_add_iff_left (coreBound * (k : Ord)), hxa]
    simpa [Nat.cast_succ, mul_add_one] using hxk
  rcases eq_zero_or_pos a with ha0 | ha_pos
  · have hxk_eq : x = coreBound * (k : Ord) := by rw [← hxa, ha0, add_zero]
    rw [hxk_eq]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero]
      intro h2
      have hpos : (0 : Ord) < y := (mul_pos coreBound_pos omega0_pos).trans_le hy
      exact hardWall_zero hR 0 le_rfl y hpos (rows2_rows1 hR h2)
    | succ m =>
      exact coreBound_mul_nat_not_rowTwo hR (Nat.succ_pos m)
        (((mul_lt_mul_iff_of_pos_left coreBound_pos).2 (natCast_lt_omega0 (m + 1))).trans_le hy)
  · intro h2
    have h1w : (1 : Ord) < ω := by simp
    have hcw : coreBound < coreBound * ω := by
      simpa [mul_one] using (mul_lt_mul_iff_of_pos_left coreBound_pos).2 h1w
    have hcy : coreBound < y := hcw.trans_le hy
    have hay : a < y := hac.trans hcy
    have h2' : rows 2 (coreBound * (k : Ord) + a) (coreBound * (k : Ord) + y) := by
      rw [hxa, coreBound_mul_nat_add_eq hy]; exact h2
    have h2a : rows 2 a y := (coreBound_shift_nat hR k ha_pos hay.le).2.1 h2'
    exact coreBound_min1_of hR a hac
      (rows1_between hR hac.le hcy.le (rows2_rows1 hR h2a))

/-- `coreBound * ω` has no proper `<₂`-predecessors in pure `R₂`. -/
theorem not_rowTwo_coreBound_mul_omega (hR : presents (· ≤ 2) false rows)
    {x : Ord} (hx : x < coreBound * ω) : ¬ rows 2 x (coreBound * ω) :=
  no_rowTwo_crossing_coreBound_mul_omega hR hx le_rfl

/-- **Pure-`R₂` bound past `coreBound · ω`:** every `y > 0` with cofinal `<₂`-predecessors
in canonical pure `R₂` satisfies `coreBound * ω < y`. -/
theorem coreBound_mul_omega_lt_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) :
    coreBound * ω < y := by
  by_contra hle
  rcases (not_lt.1 hle).eq_or_lt with rfl | hlt
  · obtain ⟨x, -, hxlt, hx2⟩ := hcof 0 hy0
    exact not_rowTwo_coreBound_mul_omega S2_presents hxlt hx2
  · obtain ⟨k, hky, hyk⟩ := exists_nat_block_of_lt_mul_omega hlt
    cases k with
    | zero =>
      simp only [zero_add, Nat.cast_one, mul_one] at hyk
      exact (coreBound_lt_of_cofinal_rowTwo hy0 hcof).not_gt hyk
    | succ m =>
      set k := m + 1
      rcases hky.eq_or_lt with rfl | hklt
      · -- `y = coreBound * (m + 1)` has no `<₂`-predecessors from `(coreBound * m, coreBound * (m+1))`
        have hbase_lt : coreBound * (m : Ord) < coreBound * (k : Ord) :=
          (mul_lt_mul_iff_of_pos_left coreBound_pos).2 (by exact_mod_cast Nat.lt_succ_self m)
        obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (coreBound * (m : Ord)) hbase_lt
        let a := x - coreBound * (m : Ord)
        have hxa : coreBound * (m : Ord) + a = x := Ordinal.add_sub_cancel_of_le hxgt.le
        have hapos : 0 < a := by
          rw [← add_lt_add_iff_left (coreBound * (m : Ord)), add_zero, hxa]; exact hxgt
        have hmul : coreBound * (k : Ord) = coreBound * (m : Ord) + coreBound := by
          simp only [k, Nat.cast_succ, mul_add_one]
        have hac : a < coreBound := by
          rw [← add_lt_add_iff_left (coreBound * (m : Ord)), hxa, ← hmul]; exact hxlt
        have h2a : S2 2 a coreBound := by
          rw [← hxa, hmul] at hx2
          exact (coreBound_shift_nat S2_presents m hapos hac.le).2.1 hx2
        exact R3CoreAgreement.not_rowTwo_coreBound hac h2a
      · let b := y - coreBound * (k : Ord)
        have hyb : coreBound * (k : Ord) + b = y := Ordinal.add_sub_cancel_of_le hklt.le
        have hb0 : 0 < b := by
          rw [← add_lt_add_iff_left (coreBound * (k : Ord)), add_zero, hyb]; exact hklt
        have hbc : b < coreBound := by
          rw [← add_lt_add_iff_left (coreBound * (k : Ord)), hyb]
          simpa [Nat.cast_succ, mul_add_one] using hyk
        have hbcof : ∀ q < b, ∃ a, q < a ∧ a < b ∧ S2 2 a b := by
          intro q hqb
          have hqlt : coreBound * (k : Ord) + q < y := by
            rw [← hyb]; exact (add_lt_add_iff_left _).2 hqb
          obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (coreBound * (k : Ord) + q) hqlt
          let a := x - coreBound * (k : Ord)
          have hxa : coreBound * (k : Ord) + a = x :=
            Ordinal.add_sub_cancel_of_le (le_self_add.trans hxgt.le)
          have hqa : q < a := by
            rw [← add_lt_add_iff_left (coreBound * (k : Ord)), hxa]; exact hxgt
          have hab : a < b := by
            rw [← add_lt_add_iff_left (coreBound * (k : Ord)), hxa, hyb]; exact hxlt
          have hapos : 0 < a := lt_of_le_of_lt zero_le hqa
          have h2a : S2 2 a b := by
            rw [← hxa, ← hyb] at hx2
            exact (coreBound_shift_nat S2_presents k hapos hab.le).2.1 hx2
          exact ⟨a, hqa, hab, h2a⟩
        exact (coreBound_lt_of_cofinal_rowTwo hb0 hbcof).not_gt hbc

/-- **Pure-`R₃` `<₃`-source bound past `coreBound · ω` (II-7):**
in every pure-`R₃` presentation `R`, every proper `<₃`-source `a` satisfies
`coreBound * ω < a`. -/
theorem coreBound_mul_omega_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    coreBound * ω < a := by
  have hge : Order.succ (coreBound * ω) ≤ a := by
    apply third_source_ge_of_pureR2 hR _ hac h
    intro b hblim hb
    obtain ⟨y, hy0, hyb, hycof⟩ := hb 0 hblim.bot_lt
    exact Order.succ_le_of_lt ((coreBound_mul_omega_lt_of_cofinal_rowTwo hy0 hycof).trans hyb)
  exact Order.succ_le_iff.1 hge

end LogicUnity.CrossRepo.RnBeyondCore
