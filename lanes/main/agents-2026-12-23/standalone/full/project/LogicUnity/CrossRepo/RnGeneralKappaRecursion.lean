-- Origin: logic-unity, module LogicUnity.CrossRepo.RnGeneralKappaRecursion; 189 of 795 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy

/-! # RnGeneralKappaRecursion

17 of the 67 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnGeneralKappaRecursion:
`canonical_hardWall_N`, `add_one_mem_canonicalRangeN`, `zero_mem_canonicalRangeN`, `lhValN`, `lhValN_mem`,
`lhValN_lt_coreBoundN`, `lhValN_valueIndex`, `lhValN_strictMono`, `lhValN_two_eq`, `HardWallConverseN`,
`hardWallConverseN_two`, `mem_canonicalRangeN_iff`.
-/

namespace LogicUnity.CrossRepo.RnGeneralKappaRecursion

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61

open Order (IsSuccLimit)

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnHardWall (hardWall_of_valueIs IsLimitOfHardWalls)

open LogicUnity.CrossRepo.RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnKappaIndex

open LogicUnity.CrossRepo.RnKappaRecursion (lhVal kappaVal lhVal_valueIndex valueIndex_lhVal kappaVal_eq_root_lhVal pureR1_rows1_iff pureR1_eps0_reaches)

open LogicUnity.CrossRepo.RnGeneralCoreHierarchy

open scoped Ordinal

private abbrev O := Ordinal.{0}

section RowOneLaws

variable {rows : Rows} {n : ℕ}

theorem rows1_congr_N {rows' : Rows} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false rows) (hR' : presents (· ≤ n) false rows') (a b : O) :
    rows 1 a b ↔ rows' 1 a b :=
  presents_unique hR hR' b 1 (Or.inr hn) a

theorem hardWall_congr_N {rows' : Rows} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false rows) (hR' : presents (· ≤ n) false rows') (H : O) :
    HardWall rows H ↔ HardWall rows' H :=
  ⟨fun h u hu y hy hr => h u hu y hy ((rows1_congr_N hn hR hR' u y).2 hr),
    fun h u hu y hy hr => h u hu y hy ((rows1_congr_N hn hR hR' u y).1 hr)⟩

theorem canonical_hardWall_N (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows)
    (v : canonicalRange n) : HardWall rows v.1 := by
  obtain ⟨c, hc, hvc⟩ := v.2
  have hlt_cb : canonicalValue n c < coreBoundN n := canonicalValue_lt_coreBoundN hc
  have hval_n : valueIs (canon (· ≤ n) false) n c (canonicalValue n c) := by
    have hspec := canonicalValue_spec hc
    have hagree := canon_all_agree_m_below_coreBoundN hn
    refine ⟨?_, ?_⟩
    · obtain ⟨f, hcov, hgr⟩ := hspec.1
      refine ⟨f, ⟨hcov.1, fun k hk i j hij => ?_⟩, hgr⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact ((presents_canon (· ≤ n) false).1 _ _).2
          (hcov.1.monotone (by simpa [rel] using hij))
      · exact (hagree (f j) ((hgr.2 ⟨j, rfl⟩).trans hlt_cb.le) k hk (f i)).1
          (hcov.2 k hk i j hij)
    · rintro y' ⟨g, hcov, hgr⟩
      by_contra hlt_y
      have hy_lt_cb : y' < coreBoundN n := (not_le.1 hlt_y).trans hlt_cb
      have hcov' : covers (canon (fun _ => True) false) n c g := by
        refine ⟨hcov.1, fun k hk i j hij => ?_⟩
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact ((presents_canon (fun _ => True) false).1 _ _).2
            (hcov.1.monotone (by simpa [rel] using hij))
        · exact (hagree (g j) ((hgr.2 ⟨j, rfl⟩).trans hy_lt_cb.le) k hk (g i)).2
            (hcov.2 k hk i j hij)
      exact (hspec.2 ⟨g, hcov', hgr⟩).not_gt (not_le.1 hlt_y)
  have hwall_n : HardWall (canon (· ≤ n) false) v.1 :=
    hvc ▸ hardWall_of_valueIs (presents_canon (· ≤ n) false) hn
      (fun _ _ hk => hk) hc hval_n
  exact (hardWall_congr_N hn (presents_canon (· ≤ n) false) hR v.1).1 hwall_n

end RowOneLaws

section SuccessorAndLimits

/-- Adding an isolated top point raises the canonical value by **exactly** `1`. -/
theorem canonicalValue_addIsolatedTop_eq {n c : ℕ} (hc : pattern n c) :
    canonicalValue n (addIsolatedTop n c) = canonicalValue n c + 1 := by
  have hc' := addIsolatedTop_pattern hc
  have hval := canonicalValue_spec hc
  have hval' := canonicalValue_spec hc'
  have hsz : size (addIsolatedTop n c) = size c + 1 := addIsolatedTop_size n c
  have hge : canonicalValue n c + 1 ≤ canonicalValue n (addIsolatedTop n c) :=
    Order.add_one_le_of_lt (canonicalValue_lt_addIsolatedTop hc)
  refine le_antisymm ?_ hge
  obtain ⟨f, hcov, hgr⟩ := hval.1
  have hR := presents_canon (fun _ => True) false
  let g : Fin (size (addIsolatedTop n c)) → O := fun i =>
    if h : i.val < size c then f ⟨i.val, h⟩ else canonicalValue n c + 1
  have hg_lt : ∀ i : Fin (size (addIsolatedTop n c)), (h : i.val < size c) →
      g i = f ⟨i.val, h⟩ := fun i h => dif_pos h
  have hg_top : ∀ i : Fin (size (addIsolatedTop n c)), ¬ i.val < size c →
      g i = canonicalValue n c + 1 := fun i h => dif_neg h
  have hcov_g : covers (canon (fun _ => True) false) n (addIsolatedTop n c) g := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val < size c
      · by_cases hj : j.val < size c
        · rw [hg_lt i hi, hg_lt j hj]; exact hcov.1 (Fin.mk_lt_mk.2 hij)
        · rw [hg_lt i hi, hg_top j hj]
          exact (hgr.2 ⟨⟨i.val, hi⟩, rfl⟩).trans_lt (lt_add_one _)
      · omega
    · intro k hk i j hij
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hle_ij : i.val ≤ j.val := by simpa [rel] using hij
        rw [hR.1]
        by_cases hj : j.val < size c
        · have hi : i.val < size c := lt_of_le_of_lt hle_ij hj
          rw [hg_lt i hi, hg_lt j hj]; exact hcov.1.monotone hle_ij
        · by_cases hi : i.val < size c
          · rw [hg_lt i hi, hg_top j hj]
            exact (hgr.2 ⟨⟨i.val, hi⟩, rfl⟩).trans le_self_add
          · rw [hg_top i hi, hg_top j hj]
      · by_cases hboth : i.val < size c ∧ j.val < size c
        · rw [hg_lt i hboth.1, hg_lt j hboth.2]
          exact hcov.2 k hk ⟨i.val, hboth.1⟩ ⟨j.val, hboth.2⟩
            ((addIsolatedTop_rel_lt hkpos hk hboth.1 hboth.2).1 hij)
        · have heq : i.val = j.val :=
            (addIsolatedTop_rel_top hkpos hk (by omega) (by omega) hboth).1 hij
          have hij_eq : i = j := Fin.ext heq
          subst hij_eq
          exact (hR.2 k hkpos trivial (g i) (g i)).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  let top : Fin (size (addIsolatedTop n c)) := ⟨size c, by omega⟩
  have hgr_g : IsGreatest (Set.range g) (canonicalValue n c + 1) := by
    refine ⟨⟨top, hg_top top (by simp [top])⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < size c
    · rw [hg_lt i hi]; exact (hgr.2 ⟨⟨i.val, hi⟩, rfl⟩).trans le_self_add
    · rw [hg_top i hi]
  exact hval'.2 ⟨g, hcov_g, hgr_g⟩

/-- `canonicalRange n` is closed under successor `+ 1` for every `n`. -/
theorem add_one_mem_canonicalRangeN {n : ℕ} {v : O} (hv : v ∈ canonicalRange n) :
    v + 1 ∈ canonicalRange n := by
  obtain ⟨c, hc, rfl⟩ := hv
  exact ⟨addIsolatedTop n c, addIsolatedTop_pattern hc, canonicalValue_addIsolatedTop_eq hc⟩

/-- `0 ∈ canonicalRange n` for every `n ≥ 1`. -/
theorem zero_mem_canonicalRangeN {n : ℕ} (hn : 1 ≤ n) : (0 : O) ∈ canonicalRange n :=
  canonicalRange_subset_of_le (by decide : 1 ≤ 1) hn
    (by
      let c0 : ℕ := encodeMatrix 1 1 (fun _ _ _ => true)
      have hsz : size c0 = 1 := size_encodeMatrix _ _ _
      have hpat : pattern 1 c0 := by
        refine ⟨by rw [hsz]; decide, ?_⟩
        intro r hr x hx y hy z hz
        rw [hsz] at hx hy hz
        have hxyz : x = 0 ∧ y = 0 ∧ z = 0 := ⟨by omega, by omega, by omega⟩
        rcases hxyz with ⟨rfl, rfl, rfl⟩
        have h1 : rel c0 (r + 1) 0 0 := by
          simp only [c0]; rw [rel_encodeMatrix _ _ _ (by omega) (by omega) (by omega) (by omega)]
        have h0 : rel c0 r 0 0 := by
          rcases Nat.eq_zero_or_pos r with rfl | hp
          · simp [rel]
          · simp only [c0]; rw [rel_encodeMatrix _ _ _ hp (by omega) (by omega) (by omega)]
        exact ⟨h1, fun _ => h0, fun _ _ => h1, fun _ _ _ => h1⟩
      refine ⟨c0, hpat, ?_⟩
      have hspec := canonicalValue_spec hpat
      have hR := presents_canon (fun _ => True) false
      let f : Fin (size c0) → O := fun _ => 0
      have hcov : covers (canon (fun _ => True) false) 1 c0 f := by
        refine ⟨fun i j hij => by omega, ?_⟩
        intro k hk i j _
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact (hR.1 0 0).2 le_rfl
        · exact (hR.2 k hkpos trivial 0 0).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      have hgr : IsGreatest (Set.range f) 0 :=
        ⟨⟨⟨0, by omega⟩, rfl⟩, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
      exact le_antisymm (hspec.2 ⟨f, hcov, hgr⟩) zero_le)

end SuccessorAndLimits

section GeneralKappaEnum

variable {rows : Rows} {n : ℕ}

/-- The `ξ`-th canonical order-`n` value `lh(κ_ξ)` for `ξ < canonicalAnswer n`
(and `coreBoundN n` above). -/
noncomputable def lhValN (n : ℕ) (ξ : O) : O :=
  if h : ξ < canonicalAnswer n then ((canonicalAnswer_iso n).symm ⟨ξ, h⟩).1 else coreBoundN n

theorem lhValN_mem {ξ : O} (hξ : ξ < canonicalAnswer n) : lhValN n ξ ∈ canonicalRange n := by
  simp only [lhValN, dif_pos hξ]
  exact ((canonicalAnswer_iso n).symm ⟨ξ, hξ⟩).2

theorem lhValN_lt_coreBoundN {ξ : O} (hξ : ξ < canonicalAnswer n) :
    lhValN n ξ < coreBoundN n := by
  obtain ⟨c, hc, hvc⟩ := lhValN_mem hξ
  rw [← hvc]
  exact canonicalValue_lt_coreBoundN hc

theorem valueIndex_lhValN {ξ : O} (hξ : ξ < canonicalAnswer n) :
    valueIndex ⟨lhValN n ξ, lhValN_mem hξ⟩ = ξ := by
  have heq : (⟨lhValN n ξ, lhValN_mem hξ⟩ : canonicalRange n) =
      (canonicalAnswer_iso n).symm ⟨ξ, hξ⟩ := Subtype.ext (by simp [lhValN, dif_pos hξ])
  rw [heq]
  change (canonicalAnswer_iso n ((canonicalAnswer_iso n).symm ⟨ξ, hξ⟩)).1 = ξ
  rw [(canonicalAnswer_iso n).apply_symm_apply]

theorem lhValN_valueIndex (v : canonicalRange n) : lhValN n (valueIndex v) = v.1 := by
  simp only [lhValN, dif_pos (valueIndex_lt_answer v)]
  have h : (⟨valueIndex v, valueIndex_lt_answer v⟩ : Set.Iio (canonicalAnswer n)) =
      canonicalAnswer_iso n v := rfl
  rw [h, (canonicalAnswer_iso n).symm_apply_apply]

theorem lhValN_strictMono {α β : O} (hαβ : α < β) (hβ : β < canonicalAnswer n) :
    lhValN n α < lhValN n β := by
  have hα : α < canonicalAnswer n := hαβ.trans hβ
  simp only [lhValN, dif_pos hα, dif_pos hβ]
  exact (canonicalAnswer_iso n).symm.strictMono (Subtype.mk_lt_mk.2 hαβ)

end GeneralKappaEnum

section Compatibility

theorem lhValN_two_eq (ξ : O) : lhValN 2 ξ = lhVal ξ := by
  by_cases hξ : ξ < canonicalAnswer 2
  · have h := lhVal_valueIndex (⟨lhValN 2 ξ, lhValN_mem hξ⟩ : canonicalRange 2)
    rw [valueIndex_lhValN hξ] at h
    exact h.symm
  · simp [lhValN, lhVal, dif_neg hξ, coreBoundN_two_eq_coreBound]

end Compatibility

section HardWallConverse

/-- Every hard wall below `coreBoundN n` is attained as an unmarked canonical order-`n` value.
Proved unconditionally below for `n = 1` and `n = 2`; open for `n ≥ 3`. -/
def HardWallConverseN (n : ℕ) : Prop :=
  ∀ H < coreBoundN n, HardWall (canon (· ≤ n) false) H → H ∈ canonicalRange n

/-- **Unconditional (`n = 2`):** `HardWallConverseN 2` holds via `mem_canonicalRange_iff`. -/
theorem hardWallConverseN_two : HardWallConverseN 2 := by
  intro H hlt hW
  rw [coreBoundN_two_eq_coreBound] at hlt
  have hW' : HardWall RnWilken313.rows H :=
    (hardWall_congr_N (by decide : 1 ≤ 2) (presents_canon (· ≤ 2) false)
      RnWilken313.presents_rows H).1 hW
  exact (mem_canonicalRange_iff RnWilken313.presents_rows).2 ⟨hlt, hW'⟩

/-- Full characterization of `canonicalRange n` assuming `HardWallConverseN n`. -/
theorem mem_canonicalRangeN_iff {n : ℕ} {rows : Rows} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false rows) (hConv : HardWallConverseN n) {v : O} :
    v ∈ canonicalRange n ↔ v < coreBoundN n ∧ HardWall rows v := by
  constructor
  · intro hv
    obtain ⟨c, hc, hvc⟩ := hv
    exact ⟨hvc ▸ canonicalValue_lt_coreBoundN hc, canonical_hardWall_N hn hR ⟨v, c, hc, hvc⟩⟩
  · rintro ⟨hlt, hW⟩
    exact hConv v hlt ((hardWall_congr_N hn (presents_canon (· ≤ n) false) hR v).2 hW)

end HardWallConverse

end LogicUnity.CrossRepo.RnGeneralKappaRecursion
