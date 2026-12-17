import LogicUnity.CrossRepo.RnGeneralCoreHierarchy
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnKappaIndex
import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.RnHardWall
import R1Calculator.Correctness

/-!
# General Pure-`R_n` (`n ≥ 1`) Carlson `κ`-Enumeration, `m ≤ n` Compatibility, and `coreBoundN` Index Laws

Formalizes in Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Row-1 Laws & Closure for arbitrary pure `R_n` (`n ≥ 1`):**
   - `lawsN`, `closedN` directly from `presents (· ≤ n) false rows`.
2. **Exact `addIsolatedTop` Successor Law (ALL `n ≥ 1`):**
   - `canonicalValue_addIsolatedTop_eq`: `canonicalValue n (addIsolatedTop n c) = canonicalValue n c + 1`.
   - `zero_mem_canonicalRangeN`, `add_one_mem_canonicalRangeN`.
   - `canonicalAnswer_add_one_lt`, `canonicalAnswer_isSuccLimit`, `coreBoundN_isSuccLimit`.
3. **General `lhValN` & `kappaValN` Enumeration (ALL `n ≥ 1`):**
   - `lhValN`, `kappaValN`, `lhValN_strictMono`, `lhValN_zero`, `lhValN_succ`.
   - `iSup_lhValN_eq_coreBoundN`, `iSup_kappaValN_eq_coreBoundN`.
   - `canonical_hardWall_N`, `canonical_root_N`, `kappaValN_strictMono`, `lhValN_lt_kappaValN_of_lt`,
     `kappaValN_le_lhValN`, `le_kappaValN`, `kappaValN_zero`, `kappaValN_succ`.
4. **Functorial `m ≤ n` Lift Compatibility & `n = 1, 2` Landmarks:**
   - `lhValN_eq_of_le`, `kappaValN_eq_of_le`, `lhValN_two_eq`, `kappaValN_two_eq`.
   - `lhValN_eps0`, `kappaValN_eps0` (for all `n ≥ 2`).
5. **`HardWallConverseN n` & Full Normal-Function Recursion / `coreBoundN` Index:**
   - Proves `hardWallConverseN_one` and `hardWallConverseN_two` unconditionally.
   - Proves `mem_canonicalRangeN_iff`, `kappaIndexIsoN`, `isKappaIndex_valueIndexN`,
     `kappaValN_limit`, `iSup_lhValN_eq_kappaValN_limit`, and `isKappaIndex_coreBoundN`
     from `HardWallConverseN n`, with unconditional instantiations at `n = 1` and `n = 2`.
6. **`R1Calculator` `< ε₀` checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.RnGeneralKappaRecursion

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (hardWall_of_valueIs IsLimitOfHardWalls)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnKappaRecursion
  (lhVal kappaVal lhVal_valueIndex valueIndex_lhVal kappaVal_eq_root_lhVal
   pureR1_rows1_iff pureR1_min1_eps0 pureR1_eps0_reaches pureR1_wall_lt_eps0
   pureR1_laws pureR1_closed)
open LogicUnity.CrossRepo.RnGeneralCoreHierarchy
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. General Row-1 Laws and Limit Closure -/

section RowOneLaws

variable {rows : Rows} {n : ℕ}

theorem rows1_trans_N (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows) {a b c : O}
    (hab : rows 1 a b) (hbc : rows 1 b c) : rows 1 a c := by
  have h1 := (hR.2 1 Nat.one_pos hn a b).1 hab
  have h2 := (hR.2 1 Nat.one_pos hn b c).1 hbc
  refine (hR.2 1 Nat.one_pos hn a c).2 ⟨h1.1.trans h2.1, fun blocks hb m p hp v hv => ?_⟩
  exact (h1.2 blocks hb m p hp v hv).trans
    (h2.2 blocks hb m p hp v fun i hi => (hv i hi).trans_le h1.1)

theorem lawsN (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows) : Laws (rows 1) where
  refl a := (hR.2 1 Nat.one_pos hn a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  le h := ((hR.2 1 Nat.one_pos hn _ _).1 h).1
  trans h1 h2 := rows1_trans_N hn hR h1 h2
  between hac hab hbc := Proofs.N61.rowOne_between hR hn hab hbc hac

theorem closedN (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows) : Closed (rows 1) := by
  intro κ L hκL hcof
  refine (hR.2 1 Nat.one_pos hn κ L).2 ⟨hκL, fun blocks hb m p hp v hv => ?_⟩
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
        have hy' := ((hR.2 1 Nat.one_pos hn κ y).1 hRy).2 [k] (by simp) m p hp v hv
        exact hy'.2 ⟨a, fun i => (Finset.le_sup (Finset.mem_univ i)).trans_lt hy, hna⟩
  | _ :: _ :: _, hb, _ => exact absurd hb (by simp)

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

/-! ### 2. Exact `addIsolatedTop` Successor Law, `0 ∈ canonicalRange n`, and Limitness -/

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

theorem zero_lt_canonicalAnswerN {n : ℕ} (hn : 1 ≤ n) : (0 : O) < canonicalAnswer n :=
  zero_le.trans_lt (valueIndex_lt_answer ⟨0, zero_mem_canonicalRangeN hn⟩)

theorem canonicalAnswer_add_one_lt {n : ℕ} {α : O} (hα : α < canonicalAnswer n) :
    α + 1 < canonicalAnswer n := by
  let v : canonicalRange n := (canonicalAnswer_iso n).symm ⟨α, hα⟩
  have hv : valueIndex v = α := by
    change (canonicalAnswer_iso n ((canonicalAnswer_iso n).symm ⟨α, hα⟩)).1 = α
    rw [(canonicalAnswer_iso n).apply_symm_apply]
  let v1 : canonicalRange n := ⟨v.1 + 1, add_one_mem_canonicalRangeN v.2⟩
  have hlt : valueIndex v < valueIndex v1 :=
    (canonicalAnswer_iso n).strictMono (show v < v1 from lt_add_one v.1)
  have hle : α + 1 ≤ valueIndex v1 := by
    rw [← hv]; exact Order.add_one_le_of_lt hlt
  exact hle.trans_lt (valueIndex_lt_answer v1)

theorem canonicalAnswer_isSuccLimit {n : ℕ} (hn : 1 ≤ n) :
    IsSuccLimit (canonicalAnswer n) :=
  Ordinal.isSuccLimit_iff.2 ⟨(zero_lt_canonicalAnswerN hn).ne', fun α hα =>
    hα.2 (lt_add_one α) (canonicalAnswer_add_one_lt hα.1)⟩

theorem coreBoundN_isSuccLimit {n : ℕ} (hn : 1 ≤ n) :
    IsSuccLimit (coreBoundN n) := by
  refine Ordinal.isSuccLimit_iff.2 ⟨?_, fun α hα => ?_⟩
  · have h0 : (0 : O) ∈ canonicalRange n := zero_mem_canonicalRangeN hn
    obtain ⟨c, hc, hvc⟩ := h0
    have hlt : (0 : O) < coreBoundN n := hvc ▸ canonicalValue_lt_coreBoundN hc
    exact hlt.ne'
  · have hex : ∃ c : {c : ℕ // pattern n c}, α < canonicalValue n c.1 := by
      by_contra hall; push Not at hall
      exact hα.1.not_ge (Ordinal.iSup_le hall)
    obtain ⟨⟨c, hc⟩, hαc⟩ := hex
    have h1 : α + 1 ≤ canonicalValue n c := Order.add_one_le_of_lt hαc
    exact hα.2 (lt_add_one α) (h1.trans_lt (canonicalValue_lt_coreBoundN hc))

end SuccessorAndLimits

/-! ### 3. General `lhValN` and `kappaValN` Enumeration (ALL `n ≥ 1`) -/

section GeneralKappaEnum

variable {rows : Rows} {n : ℕ}

/-- The `ξ`-th canonical order-`n` value `lh(κ_ξ)` for `ξ < canonicalAnswer n`
(and `coreBoundN n` above). -/
noncomputable def lhValN (n : ℕ) (ξ : O) : O :=
  if h : ξ < canonicalAnswer n then ((canonicalAnswer_iso n).symm ⟨ξ, h⟩).1 else coreBoundN n

/-- The `ξ`-th `≤₁`-minimal root `κ_ξ` of `canonicalRange n` for `ξ < canonicalAnswer n`
(and `coreBoundN n` above). -/
noncomputable def kappaValN (n : ℕ) (rows : Rows) (ξ : O) : O :=
  if h : ξ < canonicalAnswer n then root (rows 1) ((canonicalAnswer_iso n).symm ⟨ξ, h⟩).1
  else coreBoundN n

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

theorem kappaValN_eq_root_lhValN (n : ℕ) (rows : Rows) {ξ : O} (hξ : ξ < canonicalAnswer n) :
    kappaValN n rows ξ = root (rows 1) (lhValN n ξ) := by
  simp [kappaValN, lhValN, dif_pos hξ]

theorem canonical_root_N (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows)
    (v : canonicalRange n) :
    Min1 (rows 1) (root (rows 1) v.1) ∧ IsLh (rows 1) (root (rows 1) v.1) v.1 :=
  let L := lawsN hn hR
  ⟨root_min L v.1, Wall.isLh_root L (canonical_hardWall_N hn hR v)⟩

theorem lhValN_strictMono {α β : O} (hαβ : α < β) (hβ : β < canonicalAnswer n) :
    lhValN n α < lhValN n β := by
  have hα : α < canonicalAnswer n := hαβ.trans hβ
  simp only [lhValN, dif_pos hα, dif_pos hβ]
  exact (canonicalAnswer_iso n).symm.strictMono (Subtype.mk_lt_mk.2 hαβ)

theorem lhValN_zero (hn : 1 ≤ n) : lhValN n 0 = 0 := by
  have h0 : (0 : O) ∈ canonicalRange n := zero_mem_canonicalRangeN hn
  have hidx : valueIndex ⟨0, h0⟩ = 0 := by
    by_contra hne
    have hpos : (0 : O) < valueIndex ⟨0, h0⟩ := pos_iff_ne_zero.2 hne
    let w : canonicalRange n := (canonicalAnswer_iso n).symm
      ⟨0, hpos.trans (valueIndex_lt_answer ⟨0, h0⟩)⟩
    have hw_lt : w < ⟨0, h0⟩ := by
      have h1 : canonicalAnswer_iso n w < canonicalAnswer_iso n ⟨0, h0⟩ := by
        change ((canonicalAnswer_iso n) w).1 < valueIndex ⟨0, h0⟩
        rw [show canonicalAnswer_iso n w = ⟨0, hpos.trans (valueIndex_lt_answer ⟨0, h0⟩)⟩ from
          (canonicalAnswer_iso n).apply_symm_apply _]
        exact hpos
      exact (canonicalAnswer_iso n).lt_iff_lt.mp h1
    exact not_lt_zero (show w.1 < 0 from hw_lt)
  simpa [hidx] using lhValN_valueIndex ⟨0, h0⟩

/-- **Universal successor law (ALL `n ≥ 1`):** `lh(κ_{ξ+1}) = lh(κ_ξ) + 1`. -/
theorem lhValN_succ {ξ : O} (hξ : ξ < canonicalAnswer n) :
    lhValN n (ξ + 1) = lhValN n ξ + 1 := by
  have hξ1 : ξ + 1 < canonicalAnswer n := canonicalAnswer_add_one_lt hξ
  let v1 : canonicalRange n := ⟨lhValN n ξ + 1, add_one_mem_canonicalRangeN (lhValN_mem hξ)⟩
  have hidx_gt : ξ < valueIndex v1 := by
    rw [← valueIndex_lhValN hξ]
    exact (canonicalAnswer_iso n).strictMono
      (show (⟨lhValN n ξ, lhValN_mem hξ⟩ : canonicalRange n) < v1 from lt_add_one (lhValN n ξ))
  have hge : lhValN n ξ + 1 ≤ lhValN n (ξ + 1) :=
    Order.add_one_le_of_lt (lhValN_strictMono (lt_add_one ξ) hξ1)
  have hle : lhValN n (ξ + 1) ≤ lhValN n ξ + 1 := by
    by_contra hgt
    have hlt : v1 < ⟨lhValN n (ξ + 1), lhValN_mem hξ1⟩ := not_le.1 hgt
    have hidx_lt : valueIndex v1 < ξ + 1 := by
      rw [← valueIndex_lhValN hξ1]
      exact (canonicalAnswer_iso n).strictMono hlt
    exact (Order.add_one_le_of_lt hidx_gt).not_gt hidx_lt
  exact le_antisymm hle hge

theorem kappaValN_strictMono (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows)
    {α β : O} (hαβ : α < β) (hβ : β < canonicalAnswer n) :
    kappaValN n rows α < kappaValN n rows β := by
  have hα : α < canonicalAnswer n := hαβ.trans hβ
  rw [kappaValN_eq_root_lhValN n rows hα, kappaValN_eq_root_lhValN n rows hβ]
  exact (root_lt_root_iff (lawsN hn hR)
    (canonical_hardWall_N hn hR ⟨lhValN n α, lhValN_mem hα⟩)
    (canonical_hardWall_N hn hR ⟨lhValN n β, lhValN_mem hβ⟩)).2
    (lhValN_strictMono hαβ hβ)

theorem lhValN_lt_kappaValN_of_lt (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows)
    {α β : O} (hαβ : α < β) (hβ : β < canonicalAnswer n) :
    lhValN n α < kappaValN n rows β := by
  have hα : α < canonicalAnswer n := hαβ.trans hβ
  have L := lawsN hn hR
  have hmin := (canonical_root_N hn hR ⟨lhValN n β, lhValN_mem hβ⟩).1
  have hlh := (canonical_root_N hn hR ⟨lhValN n α, lhValN_mem hα⟩).2
  rw [kappaValN_eq_root_lhValN n rows hβ]
  by_contra hle
  have hlt_root : root (rows 1) (lhValN n α) < root (rows 1) (lhValN n β) := by
    have := kappaValN_strictMono hn hR hαβ hβ
    rwa [kappaValN_eq_root_lhValN n rows hα, kappaValN_eq_root_lhValN n rows hβ] at this
  exact hmin _ hlt_root (L.between hlh.1 hlt_root.le (not_lt.1 hle))

theorem kappaValN_le_lhValN (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows)
    {ξ : O} (hξ : ξ < canonicalAnswer n) :
    kappaValN n rows ξ ≤ lhValN n ξ := by
  rw [kappaValN_eq_root_lhValN n rows hξ]
  exact root_le (lawsN hn hR) (lhValN n ξ)

theorem le_kappaValN (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows)
    {ξ : O} (hξ : ξ < canonicalAnswer n) :
    ξ ≤ kappaValN n rows ξ := by
  refine WellFoundedLT.induction
    (motive := fun ξ => ξ < canonicalAnswer n → ξ ≤ kappaValN n rows ξ) ξ ?_ hξ
  intro ξ ih hξ
  refine le_of_forall_lt fun α hα => ?_
  exact (ih α hα (hα.trans hξ)).trans_lt (kappaValN_strictMono hn hR hα hξ)

theorem kappaValN_zero (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows) :
    kappaValN n rows 0 = 0 := by
  have hle := kappaValN_le_lhValN hn hR (zero_lt_canonicalAnswerN hn)
  rw [lhValN_zero hn] at hle
  exact le_antisymm hle zero_le

/-- **Universal successor law (ALL `n ≥ 1`):** `κ_{ξ+1} = lh(κ_ξ) + 1`. -/
theorem kappaValN_succ (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows)
    {ξ : O} (hξ : ξ < canonicalAnswer n) :
    kappaValN n rows (ξ + 1) = lhValN n ξ + 1 := by
  have hξ1 : ξ + 1 < canonicalAnswer n := canonicalAnswer_add_one_lt hξ
  have hge : lhValN n ξ + 1 ≤ kappaValN n rows (ξ + 1) :=
    Order.add_one_le_of_lt (lhValN_lt_kappaValN_of_lt hn hR (lt_add_one ξ) hξ1)
  have hle : kappaValN n rows (ξ + 1) ≤ lhValN n ξ + 1 := by
    rw [← lhValN_succ hξ]
    exact kappaValN_le_lhValN hn hR hξ1
  exact le_antisymm hle hge

theorem iSup_lhValN_eq_coreBoundN :
    (⨆ ξ : Set.Iio (canonicalAnswer n), lhValN n ξ.1) = coreBoundN n := by
  haveI : Small.{0} (Set.Iio (canonicalAnswer n)) := small_Iio _
  refine le_antisymm (ciSup_le' fun ξ => (lhValN_lt_coreBoundN ξ.2).le) ?_
  unfold coreBoundN
  apply Ordinal.iSup_le
  rintro ⟨c, hc⟩
  let v : canonicalRange n := ⟨canonicalValue n c, c, hc, rfl⟩
  rw [show canonicalValue n c = v.1 from rfl, ← lhValN_valueIndex v]
  exact le_ciSup Ordinal.bddAbove_of_small
    (⟨valueIndex v, valueIndex_lt_answer v⟩ : Set.Iio (canonicalAnswer n))

theorem iSup_kappaValN_eq_coreBoundN (hn : 1 ≤ n) (hR : presents (· ≤ n) false rows) :
    (⨆ ξ : Set.Iio (canonicalAnswer n), kappaValN n rows ξ.1) = coreBoundN n := by
  haveI : Small.{0} (Set.Iio (canonicalAnswer n)) := small_Iio _
  rw [← iSup_lhValN_eq_coreBoundN]
  refine le_antisymm ?_ ?_
  · refine ciSup_le' fun ξ => (kappaValN_le_lhValN hn hR ξ.2).trans
      (le_ciSup Ordinal.bddAbove_of_small (ξ : Set.Iio (canonicalAnswer n)))
  · refine ciSup_le' fun ξ => ?_
    have hξ1 : ξ.1 + 1 < canonicalAnswer n := canonicalAnswer_add_one_lt ξ.2
    exact (lhValN_lt_kappaValN_of_lt hn hR (lt_add_one ξ.1) hξ1).le.trans
      (le_ciSup Ordinal.bddAbove_of_small (⟨ξ.1 + 1, hξ1⟩ : Set.Iio (canonicalAnswer n)))

end GeneralKappaEnum

/-! ### 4. Functorial `m ≤ n` Lift Compatibility and `n = 2` / `ε₀` Landmarks -/

section Compatibility

/-- **`m ≤ n` compatibility for `lhValN`:** lifting `m` to `n` preserves `lh(κ_ξ)` verbatim
for every `ξ < canonicalAnswer m`. -/
theorem lhValN_eq_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {ξ : O}
    (hξ : ξ < canonicalAnswer m) :
    lhValN m ξ = lhValN n ξ := by
  let vm : canonicalRange m := ⟨lhValN m ξ, lhValN_mem hξ⟩
  let vn : canonicalRange n := liftCanonMN hm hmn vm
  have hidx : valueIndex vn = ξ := (valueIndex_liftMN_eq hm hmn vm).trans (valueIndex_lhValN hξ)
  have hval : lhValN n (valueIndex vn) = vn.1 := lhValN_valueIndex vn
  rw [hidx] at hval
  exact hval.symm

/-- **`m ≤ n` compatibility for `kappaValN`:** for ANY pure `R_m` and pure `R_n` presentations
(`1 ≤ m ≤ n`), `kappaValN m rowsM ξ = kappaValN n rowsN ξ` for every `ξ < canonicalAnswer m`. -/
theorem kappaValN_eq_of_le {m n : ℕ} {rowsM rowsN : Rows}
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hRM : presents (· ≤ m) false rowsM) (hRN : presents (· ≤ n) false rowsN)
    {ξ : O} (hξ : ξ < canonicalAnswer m) :
    kappaValN m rowsM ξ = kappaValN n rowsN ξ := by
  have hξn : ξ < canonicalAnswer n := hξ.trans_le (canonicalAnswer_mono hm hmn)
  rw [kappaValN_eq_root_lhValN m rowsM hξ, kappaValN_eq_root_lhValN n rowsN hξn,
    ← lhValN_eq_of_le hm hmn hξ]
  have hlt_cb : lhValN m ξ < coreBoundN m := lhValN_lt_coreBoundN hξ
  have hagree : ∀ x, rowsM 1 x (lhValN m ξ) ↔ rowsN 1 x (lhValN m ξ) := by
    intro x
    have h1 := (all_row_coreAgreement_N hRM hm (fun _ _ hr => hr)
      (lhValN m ξ) hlt_cb.le 1 hm x).2
    have h2 := (all_row_coreAgreement_N hRN (hm.trans hmn) (fun _ _ hr => hr)
      (lhValN m ξ) (hlt_cb.le.trans (by
        rcases hmn.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (coreBoundN_strictMono hm hlt).le)) 1 (hm.trans hmn) x).2
    exact h1.trans h2.symm
  unfold root
  congr 1
  ext x
  exact hagree x

theorem lhValN_two_eq (ξ : O) : lhValN 2 ξ = lhVal ξ := by
  by_cases hξ : ξ < canonicalAnswer 2
  · have h := lhVal_valueIndex (⟨lhValN 2 ξ, lhValN_mem hξ⟩ : canonicalRange 2)
    rw [valueIndex_lhValN hξ] at h
    exact h.symm
  · simp [lhValN, lhVal, dif_neg hξ, coreBoundN_two_eq_coreBound]

theorem kappaValN_two_eq (rows : Rows) (ξ : O) : kappaValN 2 rows ξ = kappaVal rows ξ := by
  by_cases hξ : ξ < canonicalAnswer 2
  · rw [kappaValN_eq_root_lhValN 2 rows hξ, kappaVal_eq_root_lhVal rows hξ, lhValN_two_eq]
  · simp [kappaValN, kappaVal, dif_neg hξ, coreBoundN_two_eq_coreBound]

/-- For ALL `n ≥ 2`, `lhValN n ε₀ = ε₀ * (ω + 1)`. -/
theorem lhValN_eps0 {n : ℕ} (hn : 2 ≤ n) : lhValN n ε₀ = ε₀ * (ω + 1) := by
  have he : (ε₀ : O) < canonicalAnswer 2 :=
    RnKappaRecursion.lt_canonicalAnswer_of_le_eps0 le_rfl
  rw [← lhValN_eq_of_le (by decide : 1 ≤ 2) hn he, lhValN_two_eq, RnKappaRecursion.lhVal_eps0]

/-- For ALL `n ≥ 2` and every pure `R_n` presentation, `kappaValN n rows ε₀ = ε₀`. -/
theorem kappaValN_eps0 {n : ℕ} {rows : Rows} (hn : 2 ≤ n)
    (hR : presents (· ≤ n) false rows) : kappaValN n rows ε₀ = ε₀ := by
  have he : (ε₀ : O) < canonicalAnswer 2 :=
    RnKappaRecursion.lt_canonicalAnswer_of_le_eps0 le_rfl
  rw [← kappaValN_eq_of_le (by decide : 1 ≤ 2) hn RnWilken313.presents_rows hR he,
    kappaValN_two_eq, RnKappaRecursion.kappaVal_eps0 RnWilken313.presents_rows]

end Compatibility

/-! ### 5. `HardWallConverseN`, Normal-Function Recursion, and `coreBoundN` Index -/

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

/-- **Unconditional (`n = 1`):** `HardWallConverseN 1` holds via `canonicalRange_eq_lt_coreBoundN`. -/
theorem hardWallConverseN_one : HardWallConverseN 1 := by
  intro H hlt hW
  rw [canonicalRange_eq_lt_coreBoundN (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)]
  refine ⟨?_, hlt⟩
  have hlt_cb2 : H < coreBoundN 2 := hlt.trans (coreBoundN_strictMono (by decide) (by decide))
  have hW2 : HardWall (canon (· ≤ 2) false) H := by
    intro u hu y hy hru
    have hH1 : H + 1 ≤ coreBoundN 1 := Order.add_one_le_of_lt hlt
    have hH1_lt_y : H + 1 ≤ y := Order.add_one_le_of_lt hy
    have hsub : canon (· ≤ 2) false 1 u (H + 1) :=
      rowOne_between (presents_canon (· ≤ 2) false) (by decide : 1 ≤ 2) (hu.trans le_self_add) hH1_lt_y hru
    have h1_all : canon (fun _ => True) false 1 u (H + 1) :=
      (all_row_coreAgreement_N (presents_canon (· ≤ 2) false) (by decide : 1 ≤ 2)
        (fun _ _ hr => hr) (H + 1)
        (hH1.trans (coreBoundN_strictMono (by decide) (by decide)).le) 1 (by decide) u).2.1 hsub
    have h1_r1 : canon (· ≤ 1) false 1 u (H + 1) :=
      (canon_all_agree_m_below_coreBoundN (by decide : 1 ≤ 1)
        (H + 1) hH1 1 le_rfl u).1 h1_all
    exact hW u hu (H + 1) (lt_add_one H) h1_r1
  exact hardWallConverseN_two H hlt_cb2 hW2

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

/-- Order isomorphism `{κ < root v | Min1 κ} ≃o Iio (valueIndex v)` under `HardWallConverseN n`. -/
noncomputable def kappaIndexIsoN {n : ℕ} {rows : Rows} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false rows) (hConv : HardWallConverseN n) (v : canonicalRange n) :
    {κ : O // Min1 (rows 1) κ ∧ κ < root (rows 1) v.1} ≃o Set.Iio (valueIndex v) := by
  have L := lawsN hn hR
  have C := closedN hn hR
  have hbelow : {w : canonicalRange n // w < v} ≃o Set.Iio (valueIndex v) :=
    StrictMono.orderIsoOfSurjective
      (fun w => ⟨valueIndex w.1, (canonicalAnswer_iso n).strictMono w.2⟩)
      (fun a b hab => Subtype.mk_lt_mk.2 ((canonicalAnswer_iso n).strictMono hab))
      (fun i => by
        let a : canonicalRange n := (canonicalAnswer_iso n).symm
          ⟨i.1, (show i.1 < valueIndex v from i.2).trans (valueIndex_lt_answer v)⟩
        have ha : valueIndex a = i.1 := by
          change (canonicalAnswer_iso n a).1 = i.1
          rw [(canonicalAnswer_iso n).apply_symm_apply]
        have hlt : a < v := by
          have : canonicalAnswer_iso n a < canonicalAnswer_iso n v := by
            change valueIndex a < valueIndex v; rw [ha]; exact i.2
          exact (canonicalAnswer_iso n).lt_iff_lt.mp this
        exact ⟨⟨a, hlt⟩, Subtype.ext ha⟩)
  have hroot : {w : canonicalRange n // w < v} ≃o
      {κ : O // Min1 (rows 1) κ ∧ κ < root (rows 1) v.1} :=
    StrictMono.orderIsoOfSurjective
      (fun w => ⟨root (rows 1) w.1.1, root_min L _,
        (root_lt_root_iff L (canonical_hardWall_N hn hR w.1)
          (canonical_hardWall_N hn hR v)).2 (show w.1.1 < v.1 from w.2)⟩)
      (fun a b hab => Subtype.mk_lt_mk.2
        ((root_lt_root_iff L (canonical_hardWall_N hn hR a.1)
          (canonical_hardWall_N hn hR b.1)).2 (show a.1.1 < b.1.1 from hab)))
      (fun κ => by
        obtain ⟨H', hW', hlt, hr⟩ := exists_wall_of_min_lt_root L C κ.2.1 κ.2.2
        have hv_lt : v.1 < coreBoundN n := by
          obtain ⟨c, hc, hvc⟩ := v.2; rw [← hvc]; exact canonicalValue_lt_coreBoundN hc
        have hmem : H' ∈ canonicalRange n :=
          (mem_canonicalRangeN_iff hn hR hConv).2 ⟨hlt.trans hv_lt, hW'⟩
        exact ⟨⟨⟨H', hmem⟩, hlt⟩, Subtype.ext hr⟩)
  exact hroot.symm.trans hbelow

theorem isKappaIndex_valueIndexN {n : ℕ} {rows : Rows} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false rows) (hConv : HardWallConverseN n) (v : canonicalRange n) :
    IsKappaIndex (rows 1) (root (rows 1) v.1) (valueIndex v) :=
  ⟨(canonical_root_N hn hR v).1, ⟨kappaIndexIsoN hn hR hConv v⟩⟩

/-- **Limit continuity (normality of `κ_n`)** for every limit `λ < canonicalAnswer n`,
under `HardWallConverseN n`. -/
theorem kappaValN_limit {n : ℕ} {rows : Rows} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false rows) (hConv : HardWallConverseN n)
    {lam : O} (hlim : IsSuccLimit lam) (hlam : lam < canonicalAnswer n) :
    kappaValN n rows lam = ⨆ ξ : Set.Iio lam, kappaValN n rows ξ.1 := by
  haveI : Small.{0} (Set.Iio lam) := small_Iio lam
  set S : O := ⨆ ξ : Set.Iio lam, kappaValN n rows ξ.1
  have hle : S ≤ kappaValN n rows lam :=
    ciSup_le' fun ξ => (kappaValN_strictMono hn hR ξ.2 hlam).le
  have hS_lim : IsLimitOfHardWalls rows S := by
    refine ⟨?_, fun α hα => ?_⟩
    · have h0 : (0 : O) < lam := hlim.bot_lt
      have h1 : (1 : O) < lam := by simpa [Order.succ_eq_add_one] using hlim.succ_lt h0
      have hpos : (0 : O) < kappaValN n rows 1 :=
        (kappaValN_zero hn hR) ▸ kappaValN_strictMono hn hR zero_lt_one (h1.trans hlam)
      exact hpos.trans_le (le_ciSup Ordinal.bddAbove_of_small (⟨1, h1⟩ : Set.Iio lam))
    · obtain ⟨⟨ξ, hξ⟩, hαξ⟩ := Ordinal.lt_iSup_iff.1 hα
      have hξ1 : ξ + 1 < lam := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hξ
      have hH_lt : lhValN n ξ < S := by
        have hlt : lhValN n ξ < kappaValN n rows (ξ + 1) :=
          lhValN_lt_kappaValN_of_lt hn hR (lt_add_one ξ) (hξ1.trans hlam)
        exact hlt.trans_le (le_ciSup Ordinal.bddAbove_of_small (⟨ξ + 1, hξ1⟩ : Set.Iio lam))
      exact ⟨lhValN n ξ, hαξ.trans_le (kappaValN_le_lhValN hn hR (hξ.trans hlam)), hH_lt,
        canonical_hardWall_N hn hR ⟨lhValN n ξ, lhValN_mem (hξ.trans hlam)⟩⟩
  refine le_antisymm ?_ hle
  by_contra hlt
  have hlt' : S < kappaValN n rows lam := not_le.1 hlt
  rw [kappaValN_eq_root_lhValN n rows hlam] at hlt'
  have L := lawsN hn hR
  have C := closedN hn hR
  obtain ⟨H', hW', hH'lt, hH'root⟩ :=
    exists_wall_of_min_lt_root L C (limit_min1 hS_lim) hlt'
  have hH'mem : H' ∈ canonicalRange n :=
    (mem_canonicalRangeN_iff hn hR hConv).2 ⟨hH'lt.trans (lhValN_lt_coreBoundN hlam), hW'⟩
  have hidx_lt : valueIndex ⟨H', hH'mem⟩ < lam := by
    rw [← valueIndex_lhValN hlam]
    exact (canonicalAnswer_iso n).strictMono
      (show (⟨H', hH'mem⟩ : canonicalRange n) < ⟨lhValN n lam, lhValN_mem hlam⟩ from hH'lt)
  set η := valueIndex ⟨H', hH'mem⟩
  have hη1 : η + 1 < lam := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hidx_lt
  have hH'eq : H' = lhValN n η := (lhValN_valueIndex ⟨H', hH'mem⟩).symm
  have hlt_S : H' < S := by
    rw [hH'eq]
    exact (lhValN_lt_kappaValN_of_lt hn hR (lt_add_one η) (hη1.trans hlam)).trans_le
      (le_ciSup Ordinal.bddAbove_of_small (⟨η + 1, hη1⟩ : Set.Iio lam))
  exact hlt_S.not_ge (hH'root ▸ root_le L H')

theorem iSup_lhValN_eq_kappaValN_limit {n : ℕ} {rows : Rows} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false rows) (hConv : HardWallConverseN n)
    {lam : O} (hlim : IsSuccLimit lam) (hlam : lam < canonicalAnswer n) :
    (⨆ ξ : Set.Iio lam, lhValN n ξ.1) = kappaValN n rows lam := by
  haveI : Small.{0} (Set.Iio lam) := small_Iio lam
  rw [kappaValN_limit hn hR hConv hlim hlam]
  refine le_antisymm ?_ ?_
  · refine ciSup_le' fun ξ => ?_
    have hξ1 : ξ.1 + 1 < lam := by simpa [Order.succ_eq_add_one] using hlim.succ_lt ξ.2
    exact (lhValN_lt_kappaValN_of_lt hn hR (lt_add_one ξ.1) (hξ1.trans hlam)).le.trans
      (le_ciSup Ordinal.bddAbove_of_small (⟨ξ.1 + 1, hξ1⟩ : Set.Iio lam))
  · refine ciSup_le' fun ξ => ?_
    exact (kappaValN_le_lhValN hn hR (ξ.2.trans hlam)).trans
      (le_ciSup Ordinal.bddAbove_of_small (ξ : Set.Iio lam))

/-- **`coreBoundN n` has `κ`-index `canonicalAnswer n`** under `HardWallConverseN n`. -/
theorem isKappaIndex_coreBoundN {n : ℕ} {rows : Rows} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false rows) (hConv : HardWallConverseN n) :
    IsKappaIndex (rows 1) (coreBoundN n) (canonicalAnswer n) := by
  have L := lawsN hn hR
  have C := closedN hn hR
  have hlim : IsLimitOfHardWalls rows (coreBoundN n) := by
    refine ⟨(coreBoundN_isSuccLimit hn).bot_lt, fun α hα => ?_⟩
    have hex : ∃ c : {c : ℕ // pattern n c}, α < canonicalValue n c.1 := by
      by_contra hall; push Not at hall
      exact hα.not_ge (Ordinal.iSup_le hall)
    obtain ⟨⟨c, hc⟩, hαc⟩ := hex
    exact ⟨canonicalValue n c, hαc, canonicalValue_lt_coreBoundN hc,
      canonical_hardWall_N hn hR ⟨canonicalValue n c, c, hc, rfl⟩⟩
  refine ⟨limit_min1 hlim, ⟨?_⟩⟩
  have hsurj : ∀ κ : {κ : O // Min1 (rows 1) κ ∧ κ < coreBoundN n},
      ∃ ξ : Set.Iio (canonicalAnswer n), kappaValN n rows ξ.1 = κ.1 := by
    rintro ⟨κ, hκmin, hκlt⟩
    obtain ⟨H, hHmem, hκH⟩ : ∃ H ∈ canonicalRange n, κ < H := by
      obtain ⟨H, hH1, hH2, hHW⟩ := hlim.2 κ hκlt
      exact ⟨H, (mem_canonicalRangeN_iff hn hR hConv).2 ⟨hH2, hHW⟩, hH1⟩
    have hH_wall := canonical_hardWall_N hn hR ⟨H, hHmem⟩
    rcases lt_or_eq_of_le (show κ ≤ root (rows 1) H from by
      by_contra hlt_r
      have := hκmin _ (not_le.1 hlt_r)
      exact absurd (L.between (root_mem L H) (not_le.1 hlt_r).le hκH.le) this) with hlt_r | heq_r
    · obtain ⟨H', hW', hH'lt, hH'root⟩ := exists_wall_of_min_lt_root L C hκmin hlt_r
      have hv_lt : H < coreBoundN n := by
        obtain ⟨c, hc, hvc⟩ := hHmem; rw [← hvc]; exact canonicalValue_lt_coreBoundN hc
      have hH'mem : H' ∈ canonicalRange n :=
        (mem_canonicalRangeN_iff hn hR hConv).2 ⟨hH'lt.trans hv_lt, hW'⟩
      refine ⟨⟨valueIndex ⟨H', hH'mem⟩, valueIndex_lt_answer ⟨H', hH'mem⟩⟩, ?_⟩
      rw [kappaValN_eq_root_lhValN n rows (valueIndex_lt_answer ⟨H', hH'mem⟩),
        lhValN_valueIndex ⟨H', hH'mem⟩, hH'root]
    · refine ⟨⟨valueIndex ⟨H, hHmem⟩, valueIndex_lt_answer ⟨H, hHmem⟩⟩, ?_⟩
      change kappaValN n rows (valueIndex ⟨H, hHmem⟩) = κ
      rw [kappaValN_eq_root_lhValN n rows (valueIndex_lt_answer ⟨H, hHmem⟩),
        lhValN_valueIndex ⟨H, hHmem⟩]
      exact heq_r.symm
  let f : Set.Iio (canonicalAnswer n) → {κ : O // Min1 (rows 1) κ ∧ κ < coreBoundN n} :=
    fun ξ => ⟨kappaValN n rows ξ.1,
      by
        rw [kappaValN_eq_root_lhValN n rows ξ.2]
        exact (canonical_root_N hn hR ⟨lhValN n ξ.1, lhValN_mem ξ.2⟩).1,
      (kappaValN_le_lhValN hn hR ξ.2).trans_lt (lhValN_lt_coreBoundN ξ.2)⟩
  exact (StrictMono.orderIsoOfSurjective f
    (fun a b hab => Subtype.mk_lt_mk.2 (kappaValN_strictMono hn hR hab b.2))
    (fun κ => by
      obtain ⟨ξ, hξ⟩ := hsurj κ
      exact ⟨ξ, Subtype.ext hξ⟩)).symm

/-- **Unconditional (`n = 1`):** `coreBoundN 1 = ε₀` has `κ`-index `canonicalAnswer 1 = ε₀`. -/
theorem isKappaIndex_coreBoundN_one {rows : Rows} (hR : presents (· ≤ 1) false rows) :
    IsKappaIndex (rows 1) (coreBoundN 1) (canonicalAnswer 1) :=
  isKappaIndex_coreBoundN (by decide) hR hardWallConverseN_one

/-- **Unconditional (`n = 2`):** `coreBoundN 2 = coreBound` has `κ`-index `canonicalAnswer 2`. -/
theorem isKappaIndex_coreBoundN_two {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    IsKappaIndex (rows 1) (coreBoundN 2) (canonicalAnswer 2) :=
  isKappaIndex_coreBoundN (by decide) hR hardWallConverseN_two

end HardWallConverse

/-! ### 6. `R1Calculator` Checks Below `ε₀` (`by decide`) and Axiom Audit -/

section CalcChecks

open R1Calculator

private def nZero : NONote := ⟨ONote.zero, by decide⟩
private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaPlus2 : NONote := ⟨ONote.oadd nOne.val 1 (ONote.oadd ONote.zero 2 ONote.zero), by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 ONote.zero, by decide⟩
private def nOmegaSqPlus2 : NONote := ⟨ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 (ONote.oadd ONote.zero 2 ONote.zero), by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩

theorem r1calc_zero_endpoint : endpoint nZero.val = nZero.val := by decide
theorem r1calc_one_endpoint : endpoint nOne.val = nOne.val := by decide
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_reaches_succ : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_omegaPlus1_endpoint : endpoint nOmegaPlus1.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_not_reach_plus2 : intervalCheck nOmega nOmegaPlus2 = false := by decide
theorem r1calc_omegaSq_endpoint : endpoint nOmegaSq.val = nOmegaSqPlus2.val := by decide
theorem r1calc_omegaPowOmega_endpoint : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide

end CalcChecks

#print axioms lawsN
#print axioms closedN
#print axioms canonical_hardWall_N
#print axioms canonicalValue_addIsolatedTop_eq
#print axioms add_one_mem_canonicalRangeN
#print axioms zero_mem_canonicalRangeN
#print axioms canonicalAnswer_isSuccLimit
#print axioms coreBoundN_isSuccLimit
#print axioms lhValN_zero
#print axioms lhValN_succ
#print axioms kappaValN_zero
#print axioms kappaValN_succ
#print axioms iSup_lhValN_eq_coreBoundN
#print axioms iSup_kappaValN_eq_coreBoundN
#print axioms lhValN_eq_of_le
#print axioms kappaValN_eq_of_le
#print axioms lhValN_two_eq
#print axioms kappaValN_two_eq
#print axioms lhValN_eps0
#print axioms kappaValN_eps0
#print axioms hardWallConverseN_one
#print axioms hardWallConverseN_two
#print axioms kappaValN_limit
#print axioms iSup_lhValN_eq_kappaValN_limit
#print axioms isKappaIndex_coreBoundN
#print axioms isKappaIndex_coreBoundN_one
#print axioms isKappaIndex_coreBoundN_two

end LogicUnity.CrossRepo.RnGeneralKappaRecursion
