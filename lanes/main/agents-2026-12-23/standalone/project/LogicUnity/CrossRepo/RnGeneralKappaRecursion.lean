-- Origin: logic-unity, module LogicUnity.CrossRepo.RnGeneralKappaRecursion; 72 of 795 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy
import LogicUnity.CrossRepo.RnHardWall

/-! (Text of the whole file in the library; not everything it names is kept here.)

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

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnHardWall (hardWall_of_valueIs)

open LogicUnity.CrossRepo.RnGeneralCoreHierarchy

open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. General Row-1 Laws and Limit Closure -/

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

/-! ### 2. Exact `addIsolatedTop` Successor Law, `0 ∈ canonicalRange n`, and Limitness -/

section SuccessorAndLimits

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

end LogicUnity.CrossRepo.RnGeneralKappaRecursion
