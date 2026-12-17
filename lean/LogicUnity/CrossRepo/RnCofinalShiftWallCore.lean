import LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq
import R1Calculator

/-!
# `CofinalShiftWall` `noShort_above`, Core-Block Isomorphism on `(L, L + coreBound)`,
# and Unconditional Instantiation at `Lω2 := coreBound * ω ^ (ω ^ 2)`

Closes the open caveat recorded in `RnShiftWallLimit` (`2026-12-16-rn-shiftwall-limit-omega-pow-omega-sq.md`):
for **every** `CofinalShiftWall rows L` in pure `R₂` (`presents (· ≤ 2) false rows`):

1. `CofinalShiftWall.noShort_above`: if `L ≤ base < d < base + coreBound` and every `u ≤ base`
   has constant `rows 1` and `rows 2` on `(base, d)`, then `¬ rows 2 L d`.
2. `CofinalShiftWall.no_rowTwo_in_core_block`: for every `y` with `L < y < L + coreBound`,
   `¬ rows 2 L y`.
3. `CofinalShiftWall.no_rowTwo_below_coreBound`: for every `d` with `0 < d < coreBound`,
   `¬ rows 2 L (L + d)`.
4. `CofinalShiftWall.core_block_const_below`: for every `u ≤ L` and `p, q ∈ (L, L + coreBound)`,
   `(rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q)`.
5. `CofinalShiftWall.shift_core_block`: for every `0 < a ≤ b < coreBound`,
   `(rows 1 (L + a) (L + b) ↔ rows 1 a b) ∧ (rows 2 (L + a) (L + b) ↔ rows 2 a b)`.
6. Unconditional instantiation at `Lω2 := coreBound * ω ^ (ω ^ 2)`.
7. Executable `R1Calculator` checks below `ε₀` (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnCofinalShiftWallCore

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection PreservesPattern)
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1 shift_row)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_pos finset_copy_in_core)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega (ShiftWall shift_of_const_on)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq
  (L2 T2 T2_shiftWall exists_T2_gt_of_lt_omega_pow_omega_sq coreBound_le_T2)
open LogicUnity.CrossRepo.RnUnmarkedCore313
  (unmarkedMaxima unmarkedMaxima_cofinal_coreBound add_lt_coreBound_of_hardWall)
open LogicUnity.CrossRepo.RnKappaIndex (canonicalRange_two_eq mem_canonicalRange_iff)
open scoped Ordinal

private abbrev O := Ordinal.{0}

private lemma one_lt_coreBound : (1 : O) < coreBound := by
  simpa using RnBeyondCore.hardWall_lt_coreBound S2_presents
    (RnBeyondCore.hardWall_add_one S2_presents (RnSerialCalibration.hardWall_zero S2_presents))

private lemma preservesPattern_of_lt {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {F : Finset O} {f : O → O}
    (h : ∀ a ∈ F, ∀ b ∈ F, a < b →
      f a < f b ∧ (rows 1 (f a) (f b) ↔ rows 1 a b) ∧ (rows 2 (f a) (f b) ↔ rows 2 a b)) :
    PreservesPattern F f := by
  have hlt : ∀ a ∈ F, ∀ b ∈ F, f a < f b ↔ a < b := fun a ha b hb =>
    ⟨fun hfab => by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact hab
      · exact absurd hfab (lt_irrefl _)
      · exact absurd ((h b hb a ha hba).1.trans hfab) (lt_irrefl _),
     fun hab => (h a ha b hb hab).1⟩
  refine ⟨?_, hlt, ?_, ?_⟩
  · intro a ha b hb
    constructor
    · intro hfab
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact absurd hfab (h a ha b hb hab).1.ne
      · rfl
      · exact absurd hfab.symm (h b hb a ha hba).1.ne
    · rintro rfl; rfl
  · intro a ha b hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp only [← (RnWilken313.agree hR).1]; exact (h a ha b hb hab).2.1
    · exact iff_of_true
        (by rw [← (RnWilken313.agree hR).1]; exact rows_refl hR one_pos (by decide) _)
        (by rw [← (RnWilken313.agree hR).1]; exact rows_refl hR one_pos (by decide) _)
    · exact iff_of_false
        (fun r => by
          rw [← (RnWilken313.agree hR).1] at r
          exact not_le_of_gt (h b hb a ha hba).1 (rows_le hR (by decide) r))
        (fun r => by
          rw [← (RnWilken313.agree hR).1] at r
          exact not_le_of_gt hba (rows_le hR (by decide) r))
  · intro a ha b hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp only [← (RnWilken313.agree hR).2]; exact (h a ha b hb hab).2.2
    · exact iff_of_true
        (by rw [← (RnWilken313.agree hR).2]; exact rows_refl hR two_pos le_rfl _)
        (by rw [← (RnWilken313.agree hR).2]; exact rows_refl hR two_pos le_rfl _)
    · exact iff_of_false
        (fun r => by
          rw [← (RnWilken313.agree hR).2] at r
          exact not_le_of_gt (h b hb a ha hba).1 (rows_le hR le_rfl r))
        (fun r => by
          rw [← (RnWilken313.agree hR).2] at r
          exact not_le_of_gt hba (rows_le hR le_rfl r))

/-! ### 1. `CofinalShiftWall` definition and core-block theorems -/

/-- `L` is a positive ordinal below which `ShiftWall`s `W` with `coreBound ≤ W` and
`W + coreBound ≤ L` occur cofinally. (Same signature as `RnShiftWallLimit.CofinalShiftWall`.) -/
structure CofinalShiftWall (rows : Rows) (L : O) : Prop where
  pos : 0 < L
  cofinal : ∀ x < L, ∃ W, x < W ∧ W + coreBound ≤ L ∧ ShiftWall rows W ∧ coreBound ≤ W

theorem CofinalShiftWall.lt_of_cofinal {rows : Rows} {L : O} (hL : CofinalShiftWall rows L)
    {x : O} (hx : x < L) : ∃ W, x < W ∧ W < L ∧ ShiftWall rows W ∧ coreBound ≤ W := by
  obtain ⟨W, hxW, hWL, hWs, hWc⟩ := hL.cofinal x hx
  have hlt : W < W + coreBound := by
    simpa using (add_lt_add_iff_left W).2 coreBound_pos
  exact ⟨W, hxW, hlt.trans_le hWL, hWs, hWc⟩

theorem CofinalShiftWall.rowOne_const_above {rows : Rows} {L : O} (hL : CofinalShiftWall rows L)
    {x p q : O} (hx : x < L) (hp : L ≤ p) (hq : L ≤ q) :
    rows 1 x p ↔ rows 1 x q := by
  obtain ⟨W, hxW, hWL, hWs, _⟩ := hL.lt_of_cofinal hx
  exact (hWs x hxW.le).1 p q (hWL.trans_le hp) (hWL.trans_le hq)

theorem CofinalShiftWall.no_rowTwo_crossing {rows : Rows} {L : O} (hL : CofinalShiftWall rows L)
    {x y : O} (hx : x < L) (hy : L ≤ y) : ¬ rows 2 x y := by
  obtain ⟨W, hxW, hWL, hWs, _⟩ := hL.lt_of_cofinal hx
  exact (hWs x hxW.le).2 y (hWL.trans_le hy)

theorem CofinalShiftWall.rowOne_all (hR : presents (· ≤ 2) false rows) {L : O}
    (hL : CofinalShiftWall rows L) {y : O} (hy : L ≤ y) : rows 1 L y := by
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
  refine ⟨hy, fun F _ => ?_⟩
  let Flow := F.filter (fun x => x < L)
  let Fhi := F.filter (fun x => L ≤ x)
  obtain ⟨W, hFlowW, hWL, hW, _⟩ :
      ∃ W, (∀ x ∈ Flow, x < W) ∧ W + coreBound ≤ L ∧ ShiftWall rows W ∧ coreBound ≤ W := by
    by_cases hne : Flow.Nonempty
    · let m := Flow.max' hne
      have hmL : m < L := (Finset.mem_filter.1 (Finset.max'_mem Flow hne)).2
      obtain ⟨W, hmW, hWL, hWs, hWc⟩ := hL.cofinal m hmL
      exact ⟨W, fun x hx => (Finset.le_max' Flow x hx).trans_lt hmW, hWL, hWs, hWc⟩
    · obtain ⟨W, _, hWL, hWs, hWc⟩ := hL.cofinal 0 hL.pos
      exact ⟨W, fun x hx => absurd ⟨x, hx⟩ hne, hWL, hWs, hWc⟩
  have hWlt : W < L := (lt_of_lt_of_le (by simpa using (add_lt_add_iff_left W).2 coreBound_pos) hWL)
  obtain ⟨g, hg_lt, hg_match⟩ := finset_copy_in_core hR Fhi
  have h1_wall : HardWall rows 1 := by
    simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)
  have h1_mem : (1 : O) ∈ unmarkedMaxima := by
    rw [← canonicalRange_two_eq]
    exact (mem_canonicalRange_iff hR).2 ⟨one_lt_coreBound, h1_wall⟩
  let f : O → O := fun x => if x < L then x else W + (1 + g x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxl : x < L
    · simp only [f, if_pos hxl]; exact hxl
    · simp only [f, if_neg hxl]
      have hxhi : x ∈ Fhi := Finset.mem_filter.2 ⟨hx, not_lt.1 hxl⟩
      have h1g : 1 + g x < coreBound :=
        add_lt_coreBound_of_hardWall h1_mem (hg_lt x hxhi)
      exact ((add_lt_add_iff_left W).2 h1g).trans_le hWL
  · intro x _ hxl; simp only [f, if_pos hxl]
  · apply preservesPattern_of_lt hR
    intro a ha b hb hab
    by_cases hal : a < L <;> by_cases hbl : b < L
    · simp only [f, if_pos hal, if_pos hbl]; exact ⟨hab, trivial, trivial⟩
    · simp only [f, if_pos hal, if_neg hbl]
      have haW : a < W := hFlowW a (Finset.mem_filter.2 ⟨ha, hal⟩)
      have h1g_pos : (0 : O) < 1 + g b := zero_lt_one.trans_le le_self_add
      have hfb_gt : W < W + (1 + g b) := lt_add_of_pos_right W h1g_pos
      have hb_gt : W < b := hWlt.trans_le (not_lt.1 hbl)
      exact ⟨haW.trans hfb_gt, (hW a haW.le).1 _ _ hfb_gt hb_gt,
        iff_of_false ((hW a haW.le).2 _ hfb_gt) ((hW a haW.le).2 _ hb_gt)⟩
    · exact absurd (hab.trans hbl) hal
    · simp only [f, if_neg hal, if_neg hbl]
      have hahi : a ∈ Fhi := Finset.mem_filter.2 ⟨ha, not_lt.1 hal⟩
      have hbhi : b ∈ Fhi := Finset.mem_filter.2 ⟨hb, not_lt.1 hbl⟩
      have hm := hg_match a hahi b hbhi hab
      have h1a_pos : (0 : O) < 1 + g a := zero_lt_one.trans_le le_self_add
      have h1ab : 1 + g a < 1 + g b := (add_lt_add_iff_left 1).2 hm.1
      refine ⟨(add_lt_add_iff_left W).2 h1ab, ?_, ?_⟩
      · rw [(hW.shift hR h1a_pos h1ab.le).1,
          shift_row hR h1_wall (Or.inl rfl) hm.1.le]
        exact hm.2.1
      · rw [(hW.shift hR h1a_pos h1ab.le).2,
          shift_row hR h1_wall (Or.inr rfl) hm.1.le]
        exact hm.2.2

/-- **Uniform `noShort_above` for any `CofinalShiftWall rows L`:** if `L ≤ base < d < base + coreBound`
and every `u ≤ base` has constant `rows 1` and `rows 2` on `(base, d)`, then `¬ rows 2 L d`. -/
theorem CofinalShiftWall.noShort_above (hR : presents (· ≤ 2) false rows) {L base d : O}
    (hL : CofinalShiftWall rows L)
    (hbd : base < d) (hdt : d < base + coreBound)
    (hC : ∀ u ≤ base, ∀ p q, base < p → p < d → base < q → q < d →
      (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q)) :
    ¬ rows 2 L d := by
  intro h2
  let δ := d - base
  have hbd_eq : base + δ = d := Ordinal.add_sub_cancel_of_le hbd.le
  have hδ_lt : δ < coreBound := by
    rw [← add_lt_add_iff_left base, hbd_eq]; exact hdt
  obtain ⟨H, hHmem, hδH⟩ := unmarkedMaxima_cofinal_coreBound hδ_lt
  obtain ⟨c, hc, hHc⟩ := hHmem
  have hval : valueIs rows 2 c (RnCarlson313.value c) :=
    RnCarlson313.transfer (fun k hk x y _ hy => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact hR.1 x y
      · rw [(RnWilken313.agree hR).1]; exact (RnCoreConverse313.agreement x y hy).1
      · rw [(RnWilken313.agree hR).2]; exact (RnCoreConverse313.agreement x y hy).2) hc
  have hH_lt_core : RnCarlson313.value c < coreBound := by
    rw [hHc]
    exact RnKappaIndex.canonical_lt_coreBound
      ⟨H, by rw [canonicalRange_two_eq]; exact ⟨c, hc, hHc⟩⟩
  have h1_wall : HardWall rows 1 := by
    simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)
  have h1_mem : (1 : O) ∈ unmarkedMaxima := by
    rw [← canonicalRange_two_eq]
    exact (mem_canonicalRange_iff hR).2 ⟨one_lt_coreBound, h1_wall⟩
  obtain ⟨g0, hg0_cov, hg0_max⟩ := hval.1
  let n := size c
  have h2w : Alexander313.Wilken.PureRelations.R2 L d := by
    rwa [(RnWilken313.agree hR).2] at h2
  have hcof : ∀ w < L, ∃ Y : Finset O, (∀ y ∈ Y, w < y ∧ y < L) ∧
      ∃ hcard : (∅ ∪ Y).card = n,
        ∀ i j : Fin n,
          (rel c 1 i.val j.val → Alexander313.Wilken.PureRelations.R1
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) ∧
          (rel c 2 i.val j.val → Alexander313.Wilken.PureRelations.R2
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) := by
    intro w hw
    obtain ⟨W, hwW, hWL, hWs, _⟩ := hL.cofinal w hw
    let f : Fin n → O := fun i => W + (1 + g0 i)
    have hf_mono : StrictMono f := fun i j hij =>
      (add_lt_add_iff_left _).2 ((add_lt_add_iff_left 1).2 (hg0_cov.1 hij))
    let Y := Finset.univ.image f
    refine ⟨Y, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨i, -, rfl⟩
      have h1g_pos : (0 : O) < 1 + g0 i := zero_lt_one.trans_le le_self_add
      have hgi_lt : g0 i < coreBound := (hg0_max.2 ⟨i, rfl⟩).trans_lt hH_lt_core
      have h1g_lt : 1 + g0 i < coreBound := add_lt_coreBound_of_hardWall h1_mem hgi_lt
      exact ⟨hwW.trans (lt_add_of_pos_right W h1g_pos),
        ((add_lt_add_iff_left W).2 h1g_lt).trans_le hWL⟩
    · have hcard : (∅ ∪ Y).card = n := by
        simp [Y, Finset.card_image_of_injective _ hf_mono.injective]
      refine ⟨hcard, fun i j => ?_⟩
      have hev : ∀ t : Fin n, (∅ ∪ Y).orderEmbOfFin hcard t = f t := fun t => by
        have := Finset.orderEmbOfFin_unique hcard (f := f)
          (fun s => by simp [Y]) hf_mono
        exact (congrArg (fun e => e t) this).symm
      rw [hev i, hev j, ← (RnWilken313.agree hR).1, ← (RnWilken313.agree hR).2]
      constructor
      · intro hP
        have hr := hg0_cov.2 1 (by decide) i j hP
        have hle := rows_le hR (by decide) hr
        have h1pos : (0 : O) < 1 + g0 i := zero_lt_one.trans_le le_self_add
        have h1le : 1 + g0 i ≤ 1 + g0 j := (add_le_add_iff_left 1).2 hle
        rw [(hWs.shift hR h1pos h1le).1, shift_row hR h1_wall (Or.inl rfl) hle]
        exact hr
      · intro hQ
        have hr := hg0_cov.2 2 le_rfl i j hQ
        have hle := rows_le hR (by decide) hr
        have h1pos : (0 : O) < 1 + g0 i := zero_lt_one.trans_le le_self_add
        have h1le : 1 + g0 i ≤ 1 + g0 j := (add_le_add_iff_left 1).2 hle
        rw [(hWs.shift hR h1pos h1le).2, shift_row hR h1_wall (Or.inr rfl) hle]
        exact hr
  obtain ⟨Y, hY, hcard, hrel⟩ :=
    RnSignedCovering313.cofinal h2w ∅ (fun _ h => absurd h (by simp))
      n (fun i j => rel c 1 i.val j.val) (fun i j => rel c 2 i.val j.val) hcof base hbd
  let emb := (∅ ∪ Y).orderEmbOfFin hcard
  have hemb_mem : ∀ i : Fin n, emb i ∈ Y := fun i =>
    (Finset.mem_union.1 ((∅ ∪ Y).orderEmbOfFin_mem hcard i)).resolve_left (by simp)
  let g1 : Fin n → O := fun i => emb i - base
  have hg1_cov : covers rows 2 c g1 := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hbi : base < emb i := (hY _ (hemb_mem i)).1
      exact RnAnFamily.sub_lt_sub_of_le hbi.le (emb.strictMono hij)
    · intro k hk i j hrel_c
      have hbi : base < emb i := (hY _ (hemb_mem i)).1
      have hbj : base < emb j := (hY _ (hemb_mem j)).1
      have hdj : emb j < d := (hY _ (hemb_mem j)).2
      have hei : base + g1 i = emb i := Ordinal.add_sub_cancel_of_le hbi.le
      have hej : base + g1 j = emb j := Ordinal.add_sub_cancel_of_le hbj.le
      have ha0 : 0 < g1 i := by
        rw [← add_lt_add_iff_left base, add_zero, hei]; exact hbi
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · rw [hR.1]
        have hr0 := hg0_cov.2 0 (by decide) i j hrel_c
        rw [hR.1] at hr0
        have hij_le : i ≤ j := by
          by_contra hlt
          exact (hg0_cov.1 (not_le.1 hlt)).not_ge hr0
        rcases hij_le.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (RnAnFamily.sub_lt_sub_of_le hbi.le (emb.strictMono hlt)).le
      · have hr1 : rows 1 (emb i) (emb j) := by
          rw [(RnWilken313.agree hR).1]
          exact (hrel i j).1 hrel_c
        have hle : g1 i ≤ g1 j := by
          rw [← add_le_add_iff_left base, hei, hej]
          exact rows_le hR (by decide) hr1
        have hsh := shift_of_const_on hR ha0 hle (fun u hu p q hp hp' hq hq' =>
          hC u hu p q hp (hp'.trans_lt (by rwa [hej])) hq (hq'.trans_lt (by rwa [hej])))
        rw [hei, hej] at hsh
        exact hsh.1.1 hr1
      · have hr2 : rows 2 (emb i) (emb j) := by
          rw [(RnWilken313.agree hR).2]
          exact (hrel i j).2 hrel_c
        have hle : g1 i ≤ g1 j := by
          rw [← add_le_add_iff_left base, hei, hej]
          exact rows_le hR (by decide) hr2
        have hsh := shift_of_const_on hR ha0 hle (fun u hu p q hp hp' hq hq' =>
          hC u hu p q hp (hp'.trans_lt (by rwa [hej])) hq (hq'.trans_lt (by rwa [hej])))
        rw [hei, hej] at hsh
        exact hsh.2.1 hr2
  have hmax_lt : ∀ i : Fin n, g1 i < δ := fun i => by
    have hbi : base < emb i := (hY _ (hemb_mem i)).1
    have hdi : emb i < d := (hY _ (hemb_mem i)).2
    have hei : base + g1 i = emb i := Ordinal.add_sub_cancel_of_le hbi.le
    rw [← add_lt_add_iff_left base, hei, hbd_eq]
    exact hdi
  by_cases hn0 : n = 0
  · have hval0 : RnCarlson313.value c = 0 := by
      obtain ⟨i, _⟩ := hg0_max.1
      exact absurd i.isLt (by omega)
    rw [hHc] at hval0
    have hδ0 : 0 < δ := by
      rw [← add_lt_add_iff_left base, add_zero, hbd_eq]; exact hbd
    exact absurd hval0 (hδ0.trans_le hδH).ne'
  · let imax : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos⟩
    have hle : ∀ i : Fin n, g1 i ≤ g1 imax := fun i => by
      by_cases h : i = imax
      · simp [h]
      · exact (hg1_cov.1 (lt_of_le_of_ne (by
          change i.val ≤ n - 1; omega) h)).le
    have hδ_le_val : RnCarlson313.value c ≤ g1 imax :=
      hval.2 ⟨g1, hg1_cov, ⟨⟨imax, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hle i⟩⟩
    rw [hHc] at hδ_le_val
    exact not_lt_of_ge (hδH.trans hδ_le_val) (hmax_lt imax)

/-- **No `<₂`-target of `L` lies strictly inside `(L, L + coreBound)`.** -/
theorem CofinalShiftWall.no_rowTwo_in_core_block (hR : presents (· ≤ 2) false rows) {L y : O}
    (hL : CofinalShiftWall rows L) (hLy : L < y) (hytop : y < L + coreBound) :
    ¬ rows 2 L y := by
  intro h2y
  let D : Set O := {d | L < d ∧ rows 2 L d}
  have hDne : D.Nonempty := ⟨y, hLy, h2y⟩
  let d := sInf D
  have hd : L < d ∧ rows 2 L d := csInf_mem hDne
  have hdt : d < L + coreBound := (csInf_le' (s := D) ⟨hLy, h2y⟩).trans_lt hytop
  have hC : ∀ u ≤ L, ∀ p q, L < p → p < d → L < q → q < d →
      (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q) := by
    intro u hu p q hLp hpd hLq hqd
    rcases hu.lt_or_eq with huL | rfl
    · exact ⟨hL.rowOne_const_above huL hLp.le hLq.le,
        iff_of_false (hL.no_rowTwo_crossing huL hLp.le) (hL.no_rowTwo_crossing huL hLq.le)⟩
    · exact ⟨iff_of_true (hL.rowOne_all hR hLp.le) (hL.rowOne_all hR hLq.le),
        iff_of_false (fun r => hpd.not_ge (csInf_le' (s := D) ⟨hLp, r⟩))
          (fun r => hqd.not_ge (csInf_le' (s := D) ⟨hLq, r⟩))⟩
  exact hL.noShort_above hR hd.1 hdt hC hd.2

/-- **Direct answer to the `RnShiftWallLimit` caveat:**
for every `d` with `0 < d < coreBound`, `¬ rows 2 L (L + d)`. -/
theorem CofinalShiftWall.no_rowTwo_below_coreBound (hR : presents (· ≤ 2) false rows) {L d : O}
    (hL : CofinalShiftWall rows L) (hd0 : 0 < d) (hd : d < coreBound) :
    ¬ rows 2 L (L + d) :=
  hL.no_rowTwo_in_core_block hR (lt_add_of_pos_right L hd0) ((add_lt_add_iff_left L).2 hd)

/-- Every `u ≤ L` has constant `rows 1` and `rows 2` on the entire core block `(L, L + coreBound)`. -/
theorem CofinalShiftWall.core_block_const_below (hR : presents (· ≤ 2) false rows) {L u p q : O}
    (hL : CofinalShiftWall rows L) (hu : u ≤ L)
    (hLp : L < p) (hp : p < L + coreBound) (hLq : L < q) (hq : q < L + coreBound) :
    (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q) := by
  rcases hu.lt_or_eq with huL | rfl
  · exact ⟨hL.rowOne_const_above huL hLp.le hLq.le,
      iff_of_false (hL.no_rowTwo_crossing huL hLp.le) (hL.no_rowTwo_crossing huL hLq.le)⟩
  · exact ⟨iff_of_true (hL.rowOne_all hR hLp.le) (hL.rowOne_all hR hLq.le),
      iff_of_false (hL.no_rowTwo_in_core_block hR hLp hp)
        (hL.no_rowTwo_in_core_block hR hLq hq)⟩

/-- **Exact core-block isomorphism above any `CofinalShiftWall`:**
for all `0 < a ≤ b < coreBound`, `(L + a, L + b)` has the exact same `rows 1` and `rows 2`
as `(a, b)`. -/
theorem CofinalShiftWall.shift_core_block (hR : presents (· ≤ 2) false rows) {L a b : O}
    (hL : CofinalShiftWall rows L) (ha : 0 < a) (hab : a ≤ b) (hb : b < coreBound) :
    (rows 1 (L + a) (L + b) ↔ rows 1 a b) ∧ (rows 2 (L + a) (L + b) ↔ rows 2 a b) :=
  shift_of_const_on hR ha hab fun _ hu _ _ hp hp' hq hq' =>
    hL.core_block_const_below hR hu hp (hp'.trans_lt ((add_lt_add_iff_left L).2 hb))
      hq (hq'.trans_lt ((add_lt_add_iff_left L).2 hb))

/-! ### 2. Unconditional Instantiation at `Lω2 := coreBound * ω ^ (ω ^ 2)` -/

noncomputable def Lω2 : O := coreBound * ω ^ (ω ^ (2 : O))

private lemma T2_add_coreBound_lt_Lω2 (k n : ℕ) : T2 k n + coreBound < Lω2 := by
  have hcb_le : coreBound ≤ T2 k n := coreBound_le_T2 k n
  have hTpos : 0 < T2 k n := coreBound_pos.trans_le hcb_le
  have hlt1 : T2 k n + coreBound ≤ T2 k n * 2 := by
    rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
    exact add_le_add_right hcb_le _
  have hlt2 : T2 k n * 2 < T2 k n * ω :=
    (mul_lt_mul_iff_right₀ hTpos).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 2)
  have heq : T2 k n * ω = L2 k (n + 1) :=
    RnBeyondCoreOmegaPowOmegaSq.T2_mul_omega_eq_L2_succ k n
  have hlt3 : L2 k (n + 1) < Lω2 :=
    (RnBeyondCoreOmegaPowOmegaSq.L2_lt_T2 k (n + 1)).trans
      (RnBeyondCoreOmegaPowOmegaSq.T2_lt_omega_pow_omega_sq k (n + 1))
  exact hlt1.trans_lt ((hlt2.trans_eq heq).trans hlt3)

theorem cofinalShiftWall_Lω2 : CofinalShiftWall S2 Lω2 :=
  ⟨mul_pos coreBound_pos (Ordinal.opow_pos _ Ordinal.omega0_pos), fun _ hx => by
    obtain ⟨k, hk⟩ := exists_T2_gt_of_lt_omega_pow_omega_sq hx
    exact ⟨T2 k 0, hk, (T2_add_coreBound_lt_Lω2 k 0).le,
      T2_shiftWall S2_presents k 0, coreBound_le_T2 k 0⟩⟩

theorem Lω2_no_rowTwo_in_core_block {y : O} (hLy : Lω2 < y) (hytop : y < Lω2 + coreBound) :
    ¬ S2 2 Lω2 y :=
  cofinalShiftWall_Lω2.no_rowTwo_in_core_block S2_presents hLy hytop

theorem Lω2_no_rowTwo_below_coreBound {d : O} (hd0 : 0 < d) (hd : d < coreBound) :
    ¬ S2 2 Lω2 (Lω2 + d) :=
  cofinalShiftWall_Lω2.no_rowTwo_below_coreBound S2_presents hd0 hd

theorem Lω2_core_block_const_below {u p q : O} (hu : u ≤ Lω2)
    (hLp : Lω2 < p) (hp : p < Lω2 + coreBound) (hLq : Lω2 < q) (hq : q < Lω2 + coreBound) :
    (S2 1 u p ↔ S2 1 u q) ∧ (S2 2 u p ↔ S2 2 u q) :=
  cofinalShiftWall_Lω2.core_block_const_below S2_presents hu hLp hp hLq hq

theorem Lω2_shift_core_block {a b : O} (ha : 0 < a) (hab : a ≤ b) (hb : b < coreBound) :
    (S2 1 (Lω2 + a) (Lω2 + b) ↔ S2 1 a b) ∧ (S2 2 (Lω2 + a) (Lω2 + b) ↔ S2 2 a b) :=
  cofinalShiftWall_Lω2.shift_core_block S2_presents ha hab hb

/-! ### 3. `R1Calculator` Corroboration Below `ε₀` (`by decide`) -/

private def oOne : ONote := .oadd 0 1 0
private def oTwo : ONote := .oadd 0 2 0
private def oOmega : ONote := .oadd oOne 1 0

/-- Kernel-checked `R1Calculator` row-1 shadows below `ε₀`:
- `endpoint ω = ω + 1`
- `endpoint (ω + 1) = ω + 1`
- `intervalCheck ω (ω + 1) = true`
- `intervalCheck ω (ω·2) = false` -/
theorem r1check_core_block_shadows :
    R1Calculator.endpoint oOmega = .oadd oOne 1 oOne ∧
    R1Calculator.endpoint (.oadd oOne 1 oOne) = .oadd oOne 1 oOne ∧
    R1Calculator.intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oOne, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 2 0, by decide⟩ = false := by
  decide

end LogicUnity.CrossRepo.RnCofinalShiftWallCore

#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.CofinalShiftWall.noShort_above
#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.CofinalShiftWall.no_rowTwo_in_core_block
#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.CofinalShiftWall.no_rowTwo_below_coreBound
#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.CofinalShiftWall.core_block_const_below
#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.CofinalShiftWall.shift_core_block
#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.cofinalShiftWall_Lω2
#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.Lω2_no_rowTwo_in_core_block
#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.Lω2_no_rowTwo_below_coreBound
#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.Lω2_core_block_const_below
#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.Lω2_shift_core_block
#print axioms LogicUnity.CrossRepo.RnCofinalShiftWallCore.r1check_core_block_shadows
