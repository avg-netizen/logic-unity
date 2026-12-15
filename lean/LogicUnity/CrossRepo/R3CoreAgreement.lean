import LogicUnity.CrossRepo.R3FirstBound
import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
import LogicUnity.CrossRepo.RnSigmaOmegaOmega

/-!
# R3CoreAgreement: pure R₃ `<₃`-sources exceed `coreBound` and agree with all of `Core(R₂)`

Continues A-R1083 (`R3First{Reduct,Laws,Bound}`, Lineages II-7).

A-R1083 proved `ε₀·(ω+1) < a` for every `<₃`-source `a` and `R₃`/`R₂` agreement through
`ε₀·(ω+1) + 1`, and reduced sharper bounds to pure-`R₂` bounds on limits of points with
cofinal `<₂`-predecessors (`third_source_ge_of_pureR2`).

This file jumps directly past the entire pure-`R₂` core (`coreBound`, Wilken's `υ₁ = 1^∞`):

1. **Pure-`R₂` core separation (`S2 := canon (· ≤ 2) false`):**
   * `coreBound_min1`: `Min1 (S2 1) coreBound` (`coreBound` has no proper `<₁`-predecessor).
   * `not_rowTwo_coreBound`: `∀ x < coreBound, ¬ S2 2 x coreBound`.
   * `canonicalValue_lt_of_cofinal_rowTwo`: if `0 < y` has cofinal `<₂`-predecessors in `S2`,
     those predecessors form an infinite `<₂`-clique (by `R3FirstLaws.rowTwo_preds_related`),
     which covers **every** valid finite order-two pattern `p` below `y`; hence
     `canonicalValue 2 p < y` for every `pattern 2 p`.
   * `coreBound_lt_of_cofinal_rowTwo`: every `0 < y` with cofinal `<₂`-predecessors in `S2`
     satisfies **`coreBound < y`** (the first rung beyond `υ₁ = coreBound`).

2. **Unconditional pure-`R₃` transfer (for every `presents (· ≤ 3) false R`):**
   * **`coreBound_lt_third_source`**: every proper `<₃`-source `a` satisfies `coreBound < a`.
   * **`canonicalValue_lt_third_source`**, **`canonicalAnswer_two_lt_third_source`**,
     **`sigma_lt_third_source`**, **`eps_omega_omega_lt_third_source`**:
     every `canonicalValue 2 p`, `canonicalAnswer 2`, `σ`, and `ε_(ω^ω)` lies strictly below
     every `<₃`-source `a`.
   * **`cofinal_rowTwo_limits_above_coreBound`**: every `<₃`-source `a` in a least-target pair
     (and in fact below any row-3 target threshold) is a limit of points `y > coreBound` that
     themselves have cofinal `<₂`-predecessors in `S2`.
   * **`rowTargets3_above_coreBound`**: `RowTargetsAbove R 3 (Order.succ coreBound)`.
   * **`agreement_through_coreBound`**: rows 0, 1, 2 of every pure-`R₃` presentation agree with
     canonical pure `R₂` at every target `≤ Order.succ coreBound` (upgrading A-R1083's
     `agreement_through_first_pair` from `ε₀·(ω+1) + 1` to `coreBound + 1`).
   * **`core_valueIs_in_R3`**: every valid order-two code `p` has the exact same unmarked
     value `canonicalValue 2 p` in every pure-`R₃` presentation as in pure `R₂`.
   * **`hardWall_iff_in_R3_below_coreBound`**: below `coreBound`, `HardWall R H ↔ HardWall S2 H`
     (`↔ H ∈ canonicalRange 2`).
-/

namespace LogicUnity.CrossRepo.R3CoreAgreement

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.R3FirstReduct
open LogicUnity.CrossRepo.R3FirstLaws
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents third_source_ge_of_pureR2)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 mem_canonicalRange_iff canonicalRange_two_eq
  canonical_lt_coreBound)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedMaxima unmarkedMaxima_cofinal_coreBound
  unmarkedOrderType_le_coreBound)
open scoped Ordinal

/-! ### 1. Pure-`R₂` core separation: `coreBound` is `≤₁`-minimal and `<₂`-suprema exceed it -/

/-- `coreBound` has no proper `<₁`-predecessor in canonical pure `R₂`. -/
theorem coreBound_min1 : Min1 (S2 1) coreBound := by
  intro u hu hrel
  obtain ⟨H, hHmem, huH⟩ := unmarkedMaxima_cofinal_coreBound hu
  rw [← canonicalRange_two_eq] at hHmem
  obtain ⟨hHlt, hHwall⟩ := (mem_canonicalRange_iff S2_presents).1 hHmem
  exact hHwall u huH coreBound hHlt hrel

/-- `coreBound` has no proper `<₂`-predecessor in canonical pure `R₂`. -/
theorem not_rowTwo_coreBound {x : Ord} (hx : x < coreBound) : ¬ S2 2 x coreBound := by
  intro h2
  exact coreBound_min1 x hx (presented_row_down S2_presents (by decide) (by decide) (by decide) h2)

/-- Cofinal `<₂`-predecessors of `y > 0` yield a strictly increasing `ℕ`-sequence of
`<₂`-predecessors below `y`. -/
theorem exists_strictMono_rowTwo_seq {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) :
    ∃ seq : ℕ → Ord, StrictMono seq ∧ (∀ n, seq n < y) ∧ ∀ n, S2 2 (seq n) y := by
  let S := {x : Ord // x < y ∧ S2 2 x y}
  obtain ⟨x0, -, hx0lt, hx0rel⟩ := hcof 0 hy0
  let start : S := ⟨x0, hx0lt, hx0rel⟩
  have hstep : ∀ s : S, ∃ t : S, s.1 < t.1 := fun s => by
    obtain ⟨x, hsx, hxy, hrel⟩ := hcof s.1 s.2.1
    exact ⟨⟨x, hxy, hrel⟩, hsx⟩
  let next : S → S := fun s => Classical.choose (hstep s)
  have hnext (s : S) : s.1 < (next s).1 := Classical.choose_spec (hstep s)
  let seqS : ℕ → S := Nat.rec start (fun _ s => next s)
  have hmono : StrictMono (fun n => (seqS n).1) :=
    strictMono_nat_of_lt_succ fun n => hnext (seqS n)
  exact ⟨fun n => (seqS n).1, hmono, fun n => (seqS n).2.1, fun n => (seqS n).2.2⟩

/-- **Clique covering theorem:** if `y > 0` has cofinal `<₂`-predecessors in canonical pure `R₂`,
then every valid finite order-two code `p` is covered strictly below `y`, so
`canonicalValue 2 p < y`. -/
theorem canonicalValue_lt_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y)
    {p : ℕ} (hp : pattern 2 p) :
    canonicalValue 2 p < y := by
  obtain ⟨seq, hmono, hlt, hrel⟩ := exists_strictMono_rowTwo_seq hy0 hcof
  let f : Fin (size p) → Ord := fun i => seq i.val
  have hf_mono : StrictMono f := fun i j hij => hmono hij
  have hf_cov : covers S2 2 p f := by
    refine ⟨hf_mono, ?_⟩
    intro r hr i j hij
    have hle : i.val ≤ j.val := by
      have h0 : rel p 0 i.val j.val := by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
        · exact hij
        · exact (hp.2 0 (by decide) i.val i.isLt j.val j.isLt j.val j.isLt).2.1 hij
        · have h1 := (hp.2 1 (by decide) i.val i.isLt j.val j.isLt j.val j.isLt).2.1 hij
          exact (hp.2 0 (by decide) i.val i.isLt j.val j.isLt j.val j.isLt).2.1 h1
      simpa [rel] using h0
    have h2 : S2 2 (seq i.val) (seq j.val) :=
      rowTwo_preds_related S2_presents (by decide) (by decide) (hmono.monotone hle)
        (hrel i.val) (hrel j.val)
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact (S2_presents.1 _ _).2 (hmono.monotone hle)
    · exact presented_row_down S2_presents (by decide) (by decide) (by decide) h2
    · exact h2
  have hpos : 0 < size p := hp.1
  let last : Fin (size p) := ⟨size p - 1, by omega⟩
  have hval : valueIs S2 2 p (canonicalValue 2 p) := by
    rw [← RnCodedMinima.codeValue_eq_canonical S2_presents hp]
    exact RnCodedMinima.codeValue_valueIs S2_presents hp
  have hle_last : canonicalValue 2 p ≤ f last := by
    apply hval.2
    refine ⟨f, hf_cov, ⟨last, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hf_mono.monotone (show i.val ≤ size p - 1 by omega)
  exact hle_last.trans_lt (hlt last.val)

/-- Any `y > 0` with cofinal `<₂`-predecessors in `S2` lies at or above `coreBound`. -/
theorem coreBound_le_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) :
    coreBound ≤ y := by
  refine le_of_forall_lt fun α hα => ?_
  obtain ⟨H, hHmem, hαH⟩ := unmarkedMaxima_cofinal_coreBound hα
  rw [← canonicalRange_two_eq] at hHmem
  obtain ⟨p, hp, rfl⟩ := hHmem
  exact hαH.trans_lt (canonicalValue_lt_of_cofinal_rowTwo hy0 hcof hp)

/-- **Strict core separation:** any `y > 0` with cofinal `<₂`-predecessors in `S2` lies
**strictly** above `coreBound` (`coreBound < y`). -/
theorem coreBound_lt_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) :
    coreBound < y := by
  apply lt_of_le_of_ne (coreBound_le_of_cofinal_rowTwo hy0 hcof)
  intro heq
  obtain ⟨x, -, hxy, hx⟩ := hcof 0 hy0
  rw [← heq] at hxy hx
  exact not_rowTwo_coreBound hxy hx

/-! ### 2. Unconditional pure-`R₃` bounds and full `Core(R₂)` agreement -/

/-- **Unconditional `<₃`-source bound above `Core(R₂)`:**
every proper `<₃`-source `a` in any pure-`R₃` presentation satisfies `coreBound < a`. -/
theorem coreBound_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    coreBound < a := by
  have hge : Order.succ coreBound ≤ a := by
    apply third_source_ge_of_pureR2 hR _ hac h
    intro b hblim hb
    obtain ⟨y, hy0, hyb, hycof⟩ := hb 0 hblim.bot_lt
    exact Order.succ_le_of_lt ((coreBound_lt_of_cofinal_rowTwo hy0 hycof).trans hyb)
  exact Order.succ_le_iff.1 hge

/-- Every valid order-two code's canonical value lies strictly below every `<₃`-source. -/
theorem canonicalValue_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) {p : ℕ} (hp : pattern 2 p) :
    canonicalValue 2 p < a :=
  (canonical_lt_coreBound ⟨canonicalValue 2 p, ⟨p, hp, rfl⟩⟩).trans
    (coreBound_lt_third_source hR hac h)

/-- `canonicalAnswer 2 < a` for every `<₃`-source `a`. -/
theorem canonicalAnswer_two_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    canonicalAnswer 2 < a := by
  rw [RnCanonicalOrderTypeLaws.canonicalAnswer_two_eq_unmarkedOrderType]
  exact unmarkedOrderType_le_coreBound.trans_lt (coreBound_lt_third_source hR hac h)

/-- `σ = iterationSup < a` for every `<₃`-source `a`. -/
theorem sigma_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    RnLimitIterationCode.iterationSup < a := by
  have hσ_lt_s : RnLimitIterationCode.iterationSup < RnSigmaOmegaBound.sOmegaValue :=
    RnSigmaOmegaBound.iterationSup_lt_sOmegaValue S2_presents
  have hs_lt : RnSigmaOmegaBound.sOmegaValue < a :=
    canonicalValue_lt_third_source hR hac h RnSigmaOmegaBound.sOmegaCode_pattern
  exact hσ_lt_s.trans hs_lt

/-- `ε_(ω^ω) < a` for every `<₃`-source `a` (via A-R1082 + `sigma_lt_third_source`). -/
theorem eps_omega_omega_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    ε_ (ω ^ ω) < a :=
  (RnSigmaOmegaOmega.epsilon_omega_omega_le_sigma S2_presents).trans_lt
    (sigma_lt_third_source hR hac h)

/-- Below any row-3 target threshold, a `<₃`-source `a` has cofinally many `<₂`-supremum
points strictly above `coreBound` in `S2`. -/
theorem cofinal_rowTwo_limits_above_coreBound {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c T : Ord} (hac : a < c) (h : R 3 a c) (hT : RowTargetsAbove R 3 T) (haT : a ≤ T) :
    ∀ ρ < a, ∃ y, ρ < y ∧ coreBound < y ∧ y < a ∧
      ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y := by
  intro ρ hρ
  have hprof := (R3FirstBound.source_pureR2_profile hR hac h hT haT).2
  have hmax : max ρ coreBound < a := max_lt hρ (coreBound_lt_third_source hR hac h)
  obtain ⟨y, hygt, hya, hycof⟩ := hprof (max ρ coreBound) hmax
  exact ⟨y, (le_max_left _ _).trans_lt hygt, (le_max_right _ _).trans_lt hygt, hya, hycof⟩

/-- No `<₃`-target lies at or below `Order.succ coreBound`. -/
theorem rowTargets3_above_coreBound {R : Rows} (hR : presents (· ≤ 3) false R) :
    RowTargetsAbove R 3 (Order.succ coreBound) := fun _ _ hac h =>
  Order.succ_le_of_lt ((coreBound_lt_third_source hR hac h).trans hac)

/-- **Full `Core(R₂)` agreement in pure `R₃`:** rows 0, 1, 2 of every pure-`R₃`
presentation agree with canonical pure `R₂` at every target `≤ Order.succ coreBound`. -/
theorem agreement_through_coreBound {R : Rows} (hR : presents (· ≤ 3) false R) :
    ∀ b, b ≤ Order.succ coreBound → ∀ k, k ≤ 2 → ∀ a, (R k a b ↔ S2 k a b) :=
  lower_two_agreement_of_rowTargets hR (rowTargets3_above_coreBound hR)

/-- **Exact preservation of all `Core(R₂)` unmarked values in pure `R₃`:**
for every valid order-two code `p`, `valueIs R 2 p (canonicalValue 2 p)` holds in every
pure-`R₃` presentation `R`. -/
theorem core_valueIs_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R)
    {p : ℕ} (hp : pattern 2 p) :
    valueIs R 2 p (canonicalValue 2 p) := by
  have hvalS : valueIs S2 2 p (canonicalValue 2 p) := by
    rw [← RnCodedMinima.codeValue_eq_canonical S2_presents hp]
    exact RnCodedMinima.codeValue_valueIs S2_presents hp
  have hvlt : canonicalValue 2 p < coreBound :=
    canonical_lt_coreBound ⟨canonicalValue 2 p, ⟨p, hp, rfl⟩⟩
  have hag := agreement_through_coreBound hR
  constructor
  · obtain ⟨f, hf, hmax⟩ := hvalS.1
    refine ⟨f, ⟨hf.1, fun r hr i j hij => ?_⟩, hmax⟩
    have hj : f j ≤ Order.succ coreBound :=
      (hmax.2 ⟨j, rfl⟩).trans (hvlt.le.trans (Order.le_succ _))
    exact (hag (f j) hj r hr (f i)).mpr (hf.2 r hr i j hij)
  · intro M ⟨g, hg, hM⟩
    rcases le_or_gt M (Order.succ coreBound) with hMle | hMgt
    · apply hvalS.2
      refine ⟨g, ⟨hg.1, fun r hr i j hij => ?_⟩, hM⟩
      have hj : g j ≤ Order.succ coreBound := (hM.2 ⟨j, rfl⟩).trans hMle
      exact (hag (g j) hj r hr (g i)).mp (hg.2 r hr i j hij)
    · exact (hvlt.trans (Order.lt_succ coreBound)).le.trans hMgt.le

/-- Below `coreBound`, `HardWall R H ↔ HardWall S2 H` (equivalently `H ∈ canonicalRange 2`)
in every pure-`R₃` presentation `R`. -/
theorem hardWall_iff_in_R3_below_coreBound {R : Rows} (hR : presents (· ≤ 3) false R)
    {H : Ord} (hH : H < coreBound) :
    HardWall R H ↔ HardWall S2 H := by
  have hag := agreement_through_coreBound hR
  have hbetweenR : ∀ {a b c : Ord}, R 1 a c → a ≤ b → b ≤ c → R 1 a b := fun hac hab hbc =>
    rowOne_between hR (by decide) hab hbc hac
  have hbetweenS : ∀ {a b c : Ord}, S2 1 a c → a ≤ b → b ≤ c → S2 1 a b := fun hac hab hbc =>
    rowOne_between S2_presents (by decide) hab hbc hac
  constructor
  · intro hw u hu y hy hrel
    have hsucc : Order.succ H ≤ Order.succ coreBound :=
      Order.succ_le_succ hH.le
    have h1 : S2 1 u (Order.succ H) :=
      hbetweenS hrel (hu.trans (Order.le_succ H)) (Order.succ_le_of_lt hy)
    have h1R : R 1 u (Order.succ H) := (hag (Order.succ H) hsucc 1 (by decide) u).mpr h1
    exact hw u hu (Order.succ H) (Order.lt_succ H) h1R
  · intro hw u hu y hy hrel
    have hsucc : Order.succ H ≤ Order.succ coreBound :=
      Order.succ_le_succ hH.le
    have h1 : R 1 u (Order.succ H) :=
      hbetweenR hrel (hu.trans (Order.le_succ H)) (Order.succ_le_of_lt hy)
    have h1S : S2 1 u (Order.succ H) := (hag (Order.succ H) hsucc 1 (by decide) u).mp h1
    exact hw u hu (Order.succ H) (Order.lt_succ H) h1S

end LogicUnity.CrossRepo.R3CoreAgreement

#print axioms LogicUnity.CrossRepo.R3CoreAgreement.coreBound_min1
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.not_rowTwo_coreBound
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.canonicalValue_lt_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.coreBound_lt_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.coreBound_lt_third_source
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.canonicalValue_lt_third_source
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.canonicalAnswer_two_lt_third_source
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.sigma_lt_third_source
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.eps_omega_omega_lt_third_source
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.agreement_through_coreBound
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.core_valueIs_in_R3
#print axioms LogicUnity.CrossRepo.R3CoreAgreement.hardWall_iff_in_R3_below_coreBound
