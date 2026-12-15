import LogicUnity.CrossRepo.RnSigmaOmegaOmega
import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.RnIndexCalibrationEpsilon
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws

/-!
# Value-index (κ-index) calibration to `ε_(ω^ω)` and refutation of `ι(B j) = ε_j`

Combines A-R1057 (`RnKappaIndex`, `RnKappaIndexValue`), A-R1055 (`RnIndexCalibrationCore`),
and A-R1082 (`RnSigmaOmegaOmega`) to transfer the level-`m` pattern lower bound from ordinal
height `c` to the canonical value index `idxBelow c` (the order type of canonical values /
`≤₁`-minimal ordinals strictly below `c`).

Key trick: in `RnSigmaOmegaOmega.rank`, reflecting a witness below `x` only guarantees `z' < x`,
which does not force `idxBelow z' < idxBelow x` when `[z', x)` contains no hard wall.
Using transitivity of `rows 1` (`RnKappaIndex.laws`), we reflect below `root (rows 1) x`
instead; then `RnKappaIndex.exists_wall_of_min_lt_root` supplies a hard wall between `z'` and
`root (rows 1) x`, forcing `idxBelow x' < idxBelow x`.

Main results (all unconditional from `presents (· ≤ 2) false rows`, except §5):

1. `rank_idx`: if `x < coreBound`, `rows 1 x y`, and `Cov rows t x y`, then
   `ω ^ val t ∣ idxBelow x`.
2. `epsilon_dvd_idxBelow`, **`epsilon_le_idxBelow`**: for any `Pat rows L c e` with
   `c < coreBound`, `ε_(idx L) ∣ idxBelow c` and `ε_(idx L) ≤ idxBelow c`.
3. **`epsilon_omega_pow_le_valueIndex_B`**: for every `n ≥ 1`, `ε_(ω^n) ≤ valueIndex (B n)`.
4. **Unconditional refutation of A-R1055's `ι(B j) = ε_j` conjecture**:
   - `epsilon_lt_valueIndex_B`: `ε_n < valueIndex (B n)` for every `n ≥ 1`.
   - `encoder_ne_iteration`: `RnEncoderUnitForest.encoder 2` does not extend
     `RnSharedRootBoundary.Key.iteration j` for any `j : ℕ`, refuting `encoder_extends_all_iff`.
   - `encoder_src1_lt_nu`: `encoder 2 src1 h < ν` (so `src1` of rank `ε_ω` does not map to `ν`).
5. **Unconditional `canonicalAnswer 2` bound and encoder domain**:
   - **`epsilon_omega_omega_le_valueIndex_nu`**: `ε_(ω^ω) ≤ valueIndex ν`.
   - **`epsilon_omega_omega_lt_canonicalAnswer`**: `ε_(ω^ω) < canonicalAnswer 2`
     (and `< unmarkedOrderType`), improving A-R1055's `ε₀·ω^ω < canonicalAnswer 2`.
   - `encoder_defined_le_epsilon_omega_omega`: `RnEncoderUnitForest.encoder 2` is
     unconditionally defined on all `UnitForest.U` terms with `U.t x ≤ ε_(ω^ω)`.
6. **Conditional exactness under A-R1082's upper witnesses `(U_n)`**:
   - `valueIndex_B_eq_of_upper`, `kappaIndex_B_eq_of_upper`: `valueIndex (B n) = ε_(ω^n)` and
     `IsKappaIndex (rows 1) (ε_(ω^n)) (ε_(ω^n))`.
   - `valueIndex_nu_eq_of_upper`, `kappaIndex_sigma_eq_of_upper`: `valueIndex ν = ε_(ω^ω)` and
     `IsKappaIndex (rows 1) (ε_(ω^ω)) (ε_(ω^ω))`.
-/

namespace LogicUnity.CrossRepo.RnIndexOmegaOmega

open OriginalProblems.Patterns Ordinal Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnEncoderUnitForest
open LogicUnity.CrossRepo.RnEncoderFamilies
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.comp Ex.guard Ex.reflect
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open LogicUnity.CrossRepo.RnSigmaOmegaOmega (Pat Tm Cov val idx key pattern_lemma
  exists_term dom pat_of_level iSup_epsilon_omega_pow)
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. Order type of canonical values strictly below `x` -/

/-- The set of successor value-indices of canonical values strictly below `x`. -/
def idxSet (x : Ord) : Set Ord :=
  {α : Ord | ∃ w : canonicalRange 2, w.1 < x ∧ α = Order.succ (valueIndex w)}

theorem idxSet_bddAbove (x : Ord) : BddAbove (idxSet x) := by
  refine ⟨canonicalAnswer 2, ?_⟩
  rintro α ⟨w, -, rfl⟩
  exact Order.succ_le_of_lt (valueIndex_lt_answer w)

/-- Order type of canonical values strictly below `x`. -/
noncomputable def idxBelow (x : Ord) : Ord := sSup (idxSet x)

theorem succ_valueIndex_le_idxBelow {w : canonicalRange 2} {x : Ord} (hw : w.1 < x) :
    Order.succ (valueIndex w) ≤ idxBelow x :=
  le_csSup (idxSet_bddAbove x) ⟨w, hw, rfl⟩

theorem idxBelow_le_of {x β : Ord}
    (h : ∀ w : canonicalRange 2, w.1 < x → Order.succ (valueIndex w) ≤ β) :
    idxBelow x ≤ β := by
  by_cases hne : (idxSet x).Nonempty
  · refine csSup_le hne ?_
    rintro α ⟨w, hw, rfl⟩
    exact h w hw
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [idxBelow, hne]

theorem exists_lt_of_lt_idxBelow {x α : Ord} (hα : α < idxBelow x) :
    ∃ w : canonicalRange 2, w.1 < x ∧ α < Order.succ (valueIndex w) := by
  have hne : (idxSet x).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [idxBelow, hemp] at hα
  obtain ⟨γ, ⟨w, hw, rfl⟩, hαγ⟩ := exists_lt_of_lt_csSup hne hα
  exact ⟨w, hw, hαγ⟩

theorem idxBelow_mono {x y : Ord} (hxy : x ≤ y) : idxBelow x ≤ idxBelow y :=
  idxBelow_le_of fun _ hw => succ_valueIndex_le_idxBelow (hw.trans_le hxy)

theorem idxBelow_le_val (x : Ord) : idxBelow x ≤ x :=
  idxBelow_le_of fun w hw =>
    Order.succ_le_of_lt ((RnIndexCalibration.valueIndex_le_val w).trans_lt hw)

theorem idxBelow_eq_valueIndex (v : canonicalRange 2) : idxBelow v.1 = valueIndex v := by
  apply le_antisymm
  · exact idxBelow_le_of fun w hw =>
      Order.succ_le_of_lt ((valueIndex_lt_iff w v).2 hw)
  · refine le_of_forall_lt fun α hα => ?_
    obtain ⟨w, hw⟩ := valueIndex_surjective_below (hα.trans (valueIndex_lt_answer v))
    have hlt : valueIndex w < valueIndex v := by rw [hw]; exact hα
    have hwv : w.1 < v.1 := (valueIndex_lt_iff w v).1 hlt
    rw [← hw]
    exact (Order.lt_succ (valueIndex w)).trans_le (succ_valueIndex_le_idxBelow hwv)

theorem lt_root_of_canonical_lt (hR : presents (· ≤ 2) false rows)
    {w : canonicalRange 2} {x : Ord} (hwx : w.1 < x) :
    w.1 < root (rows 1) x := by
  by_contra hle
  push Not at hle
  exact canonical_hardWall hR w (root (rows 1) x) hle x hwx (root_mem (laws hR) x)

theorem idxBelow_eq_root (hR : presents (· ≤ 2) false rows) (x : Ord) :
    idxBelow x = idxBelow (root (rows 1) x) := by
  apply le_antisymm
  · exact idxBelow_le_of fun w hw =>
      succ_valueIndex_le_idxBelow (lt_root_of_canonical_lt hR hw)
  · exact idxBelow_mono (root_le (laws hR) x)

/-- **Strictness below the root.** If `x < coreBound` and `y < root (rows 1) x`, then
`idxBelow y < idxBelow x`. -/
theorem idxBelow_lt_of_lt_root (hR : presents (· ≤ 2) false rows) {x y : Ord}
    (hx : x < coreBound) (hy : y < root (rows 1) x) :
    idxBelow y < idxBelow x := by
  have hry : root (rows 1) y < root (rows 1) x := (root_le (laws hR) y).trans_lt hy
  obtain ⟨H', hW', hHlt, hHroot⟩ :=
    exists_wall_of_min_lt_root (laws hR) (closed hR) (root_min (laws hR) y) hry
  let w' : canonicalRange 2 :=
    ⟨H', (mem_canonicalRange_iff hR).2 ⟨hHlt.trans hx, hW'⟩⟩
  have heq : idxBelow y = valueIndex w' := by
    rw [idxBelow_eq_root hR y, ← hHroot, ← idxBelow_eq_root hR H', idxBelow_eq_valueIndex w']
  rw [heq]
  exact (Order.lt_succ (valueIndex w')).trans_le (succ_valueIndex_le_idxBelow hHlt)

theorem idxBelow_pos_of_pos {x : Ord} (hx : 0 < x) : 0 < idxBelow x := by
  let z : canonicalRange 2 := ⟨0, RnIndexCalibration.zero_mem RnIndexCalibration.P_mem⟩
  exact (zero_le.trans_lt (Order.lt_succ (valueIndex z))).trans_le (succ_valueIndex_le_idxBelow hx)

/-! ### 2. Rank lemma and source-index lower bound for `Pat rows L` -/

/-- Reflect a covered term below a `≤₁`-predecessor `r ≤ x` reaching `y`. -/
theorem wrap_reflect_at (hR : presents (· ≤ 2) false rows) {r x y z : Ord} {c : Tm}
    (hry : rows 1 r y) (hrx : r ≤ x) (hz : z < y) (hC : Cov rows c x z)
    (hxz : rows 1 x z) {u : Ord} (hu : u < r) :
    ∃ z' < r, ∃ x', u < x' ∧ (Cov rows c x' z' ∧ rows 1 x' z') := by
  have hΦ : Ex rows (fun u z => ∃ x', u < x' ∧ (Cov rows c x' z ∧ rows 1 x' z)) :=
    Ex.lt.comp ((Cov.ex c).guard (by decide)) (fun _ _ h => h.1.le)
  exact hΦ.reflect hR hry hu ⟨z, hz, x, hu.trans_le hrx, hC, hxz⟩

/-- **Rank lemma on value indices.** If `x < coreBound`, `x ≤₁ y`, and `t` is covered in
`(x, y]`, then `ω ^ val t ∣ idxBelow x`. -/
theorem rank_idx (hR : presents (· ≤ 2) false rows) :
    ∀ v : Ord, ∀ t : Tm, val t = v →
      ∀ x y, x < coreBound → rows 1 x y → Cov rows t x y → ω ^ v ∣ idxBelow x := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t ht x y hx hxy hC
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun α hα => ?_
    obtain ⟨w, hwx, hαw⟩ := exists_lt_of_lt_idxBelow hα
    have hw_lt_rx : w.1 < root (rows 1) x := lt_root_of_canonical_lt hR hwx
    obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := dom hR t x y hC β (by rw [ht]; exact hβ)
    have hxz : rows 1 x z := rowOne_between hR (by decide) hCs.le hz.le hxy
    have hry : rows 1 (root (rows 1) x) y := (laws hR).trans (root_mem (laws hR) x) hxy
    obtain ⟨z', hz', x', hwx', hCx, hx'1⟩ :=
      wrap_reflect_at hR hry (root_le (laws hR) x) hz hCs hxz hw_lt_rx
    have hx'_lt_rx : x' < root (rows 1) x := hCx.le.trans_lt hz'
    have hx'_cb : x' < coreBound := (hx'_lt_rx.trans_le (root_le (laws hR) x)).trans hx
    refine ⟨idxBelow x', hαw.trans_le (succ_valueIndex_le_idxBelow hwx'),
      idxBelow_lt_of_lt_root hR hx hx'_lt_rx, ?_⟩
    exact (opow_dvd_opow ω hs1).trans (IH (val s) (ht ▸ hs2) s rfl x' z' hx'_cb hx'1 hCx)

/-- The canonical value index below the source of a `Pat L` pattern is a multiple of
`ε_(idx L)`. -/
theorem epsilon_dvd_idxBelow (hR : presents (· ≤ 2) false rows) {L : List ℕ} {c e : Ord}
    (hc : c < coreBound) (h : Pat rows L c e) : ε_ (idx L) ∣ idxBelow c := by
  rw [← omega0_opow_epsilon]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun α hα => ?_
  obtain ⟨w, hwc, hαw⟩ := exists_lt_of_lt_idxBelow hα
  have hw_lt_rc : w.1 < root (rows 1) c := lt_root_of_canonical_lt hR hwc
  obtain ⟨t, hto, ht1, -⟩ := exists_term L β hβ
  obtain ⟨b, -, hcb, h2, hin⟩ := key hR L h
  obtain ⟨y, hyb, hCy⟩ := (pattern_lemma hR hcb h2 hin t hto).2 c hcb
  have hcb1 : rows 1 c b := rowOne_of_rowTwo hR h2
  have hcy1 : rows 1 c y := rowOne_between hR (by decide) hCy.le hyb.le hcb1
  have hrb1 : rows 1 (root (rows 1) c) b := (laws hR).trans (root_mem (laws hR) c) hcb1
  obtain ⟨z', hz', x', hwx', hCx, hx'1⟩ :=
    wrap_reflect_at hR hrb1 (root_le (laws hR) c) hyb hCy hcy1 hw_lt_rc
  have hx'_lt_rc : x' < root (rows 1) c := hCx.le.trans_lt hz'
  have hx'_cb : x' < coreBound := (hx'_lt_rc.trans_le (root_le (laws hR) c)).trans hc
  refine ⟨idxBelow x', hαw.trans_le (succ_valueIndex_le_idxBelow hwx'),
    idxBelow_lt_of_lt_root hR hc hx'_lt_rc, ?_⟩
  exact (opow_dvd_opow ω ht1).trans (rank_idx hR _ t rfl x' z' hx'_cb hx'1 hCx)

/-- **Source-index bound.** For any `Pat L` pattern with source below `coreBound`,
`ε_(idx L) ≤ idxBelow c`. -/
theorem epsilon_le_idxBelow (hR : presents (· ≤ 2) false rows) {L : List ℕ} {c e : Ord}
    (hc : c < coreBound) (h : Pat rows L c e) : ε_ (idx L) ≤ idxBelow c := by
  obtain ⟨b, -, hcb, h2, -⟩ := key hR L h
  have h0 : (0 : Ord) < c := (Proofs.N61.strict_row_source_isLimit hR
    (by decide : 0 < 2) (by decide) hcb h2).bot_lt
  exact le_of_dvd (idxBelow_pos_of_pos h0).ne' (epsilon_dvd_idxBelow hR hc h)

/-- **Level-`m` index bound.** If `1 ≤ m`, `c < coreBound`, `c <₂ b`, and `c ≤₁ b + m`,
then `ε_(ω^m) ≤ idxBelow c`. -/
theorem epsilon_omega_pow_le_idxBelow (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m)
    {c b : Ord} (hc : c < coreBound) (hcb : c < b) (h2 : rows 2 c b)
    (h1 : rows 1 c (b + (m : Ord))) : ε_ (ω ^ (m : Ord)) ≤ idxBelow c := by
  have := epsilon_le_idxBelow hR hc (pat_of_level hR hm hcb h2 h1)
  simpa [idx] using this

/-! ### 3. Unconditional lower bounds on `valueIndex (B n)`, `valueIndex ν`, and `canonicalAnswer 2` -/

/-- **`ε_(ω^n) ≤ valueIndex (B n)`** for every `n ≥ 1` (unconditional). -/
theorem epsilon_omega_pow_le_valueIndex_B (hR : presents (· ≤ 2) false rows)
    (n : ℕ) (hn : 1 ≤ n) : ε_ (ω ^ (n : Ord)) ≤ valueIndex (B n) := by
  obtain ⟨r, c, b, -, hcb, -, hc1, hp, hv⟩ := RnWilkenLandmarksSibling.value_pair hR n
  have hBval : (B n).1 = b + (n : Ord) := hv
  have hcB : c < (B n).1 := hBval ▸ hcb.trans_le le_self_add
  have hc_cb : c < coreBound := hcB.trans (canonical_lt_coreBound (B n))
  calc ε_ (ω ^ (n : Ord)) ≤ idxBelow c :=
        epsilon_omega_pow_le_idxBelow hR hn hc_cb hcb hp hc1
    _ ≤ idxBelow (B n).1 := idxBelow_mono hcB.le
    _ = valueIndex (B n) := idxBelow_eq_valueIndex (B n)

/-- **`ε_(ω^ω) ≤ valueIndex ν`** for the least canonical value `ν` above `σ`. -/
theorem epsilon_omega_omega_le_valueIndex_nu (hR : presents (· ≤ 2) false rows)
    (ν : canonicalRange 2)
    (hν : IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val} ν) :
    ε_ (ω ^ ω) ≤ valueIndex ν := by
  rw [← iSup_epsilon_omega_pow]
  refine Ordinal.iSup_le fun n => ?_
  have hBn_lt_nu : B (n + 1) < ν := by
    show (B (n + 1)).1 < ν.1
    exact (RnLimitIterationCode.value_lt_iterationSup hR (n + 1)).trans hν.1
  exact (epsilon_omega_pow_le_valueIndex_B hR (n + 1) (by omega)).trans
    ((valueIndex_lt_iff (B (n + 1)) ν).2 hBn_lt_nu).le

/-- **`ε_(ω^ω) < canonicalAnswer 2`** (unconditional; improves A-R1055's `ε₀·ω^ω < canonicalAnswer 2`). -/
theorem epsilon_omega_omega_lt_canonicalAnswer : ε_ (ω ^ ω) < canonicalAnswer 2 := by
  obtain ⟨ν, hν, -, -, -⟩ := exists_least_above_iterationSup RnWilken313.presents_rows
  exact (epsilon_omega_omega_le_valueIndex_nu RnWilken313.presents_rows ν hν).trans_lt
    (valueIndex_lt_answer ν)

/-- **`ε_(ω^ω) < unmarkedOrderType`** (unconditional). -/
theorem epsilon_omega_omega_lt_unmarkedOrderType :
    ε_ (ω ^ ω) < RnUnmarkedCore313.unmarkedOrderType := by
  rw [← RnCanonicalOrderTypeLaws.canonicalAnswer_two_eq_unmarkedOrderType]
  exact epsilon_omega_omega_lt_canonicalAnswer

/-- The order-type continuous Candidate A encoder (`RnEncoderUnitForest.encoder 2`) is
unconditionally defined on all `UnitForest.U` terms of rank `≤ ε_(ω^ω)`. -/
theorem encoder_defined_le_epsilon_omega_omega {x : U} (hx : U.t x ≤ ε_ (ω ^ ω)) :
    U.t x < canonicalAnswer 2 :=
  hx.trans_lt epsilon_omega_omega_lt_canonicalAnswer

/-! ### 4. Unconditional refutation of `ι(B j) = ε_j` and of encoder extension on `B(j)` / `src1 ↦ ν` -/

theorem natCast_lt_omega0_opow {n : ℕ} (hn : 1 ≤ n) : (n : Ord) < ω ^ (n : Ord) := by
  have h1 : (1 : Ord) ≤ (n : Ord) := by exact_mod_cast hn
  calc (n : Ord) < ω := natCast_lt_omega0 n
    _ = ω ^ (1 : Ord) := (opow_one ω).symm
    _ ≤ ω ^ (n : Ord) := opow_le_opow_right omega0_pos h1

/-- **Refutation of A-R1055's `ι(B n) = ε_n` conjecture.** For every `n ≥ 1`,
`ε_n < ε_(ω^n) ≤ valueIndex (B n)`. -/
theorem epsilon_lt_valueIndex_B (hR : presents (· ≤ 2) false rows)
    (n : ℕ) (hn : 1 ≤ n) : ε_ (n : Ord) < valueIndex (B n) :=
  (veblen_lt_veblen_iff_right.2 (natCast_lt_omega0_opow hn)).trans_le
    (epsilon_omega_pow_le_valueIndex_B hR n hn)

theorem valueIndex_B_ne_epsilon (hR : presents (· ≤ 2) false rows)
    (n : ℕ) (hn : 1 ≤ n) : valueIndex (B n) ≠ ε_ (n : Ord) :=
  (epsilon_lt_valueIndex_B hR n hn).ne'

/-- `RnEncoderUnitForest.encoder 2` does **not** extend `RnSharedRootBoundary.Key.iteration j`
for any `j : ℕ`: its value at `source (.iteration j)` lies strictly below `B (j + 1)`. -/
theorem encoder_iteration_lt_B (j : ℕ) :
    ∃ h : U.t (RnSharedRootBoundary.source (.iteration j)) < canonicalAnswer 2,
      encoder 2 (RnSharedRootBoundary.source (.iteration j)) h <
        familyValue (.iteration j) := by
  have hrank : U.t (RnSharedRootBoundary.source (.iteration j)) = ε_ ((j + 1 : ℕ) : Ord) :=
    RnSharedRootBoundary.source_value (.iteration j)
  have hlt : U.t (RnSharedRootBoundary.source (.iteration j)) <
      valueIndex (familyValue (.iteration j)) := by
    rw [hrank]
    exact epsilon_lt_valueIndex_B RnWilken313.presents_rows (j + 1) (by omega)
  have hdom : U.t (RnSharedRootBoundary.source (.iteration j)) < canonicalAnswer 2 :=
    hlt.trans (valueIndex_lt_answer _)
  refine ⟨hdom, ?_⟩
  rw [← RnEncoderCore.idx_lt, valueIndex_encoder]
  exact hlt

/-- **Refutation of `encoder_extends_all_iff`.** The order-type continuous encoder does not
retain all V/W/B family values. -/
theorem not_encoder_extends_all :
    ¬ (∀ p : RnSharedRootBoundary.Key,
        ∃ h : U.t (RnSharedRootBoundary.source p) < canonicalAnswer 2,
          encoder 2 (RnSharedRootBoundary.source p) h = familyValue p) := by
  intro hall
  obtain ⟨h, heq⟩ := hall (.iteration 0)
  obtain ⟨h', hlt⟩ := encoder_iteration_lt_B 0
  have : encoder 2 (RnSharedRootBoundary.source (.iteration 0)) h =
      encoder 2 (RnSharedRootBoundary.source (.iteration 0)) h' := rfl
  rw [this] at heq
  exact hlt.ne heq

/-- **`encoder 2 src1 < ν` (unconditional).** The first limit source `src1` (rank `ε_ω`)
maps strictly below `ν`; in particular `valueIndex ν ≠ ε_ω`. -/
theorem encoder_src1_lt_nu (ν : canonicalRange 2)
    (hν : IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val} ν) :
    ∃ h : U.t src1 < canonicalAnswer 2, encoder 2 src1 h < ν := by
  have hsrc : U.t src1 = ε_ (ω : Ord) := RnLimitIterationSource.first_limitRow_value
  have hω_lt : (ω : Ord) < ω ^ ω := by
    calc (ω : Ord) = ω ^ (1 : Ord) := (opow_one ω).symm
      _ < ω ^ ω := (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
  have hlt : U.t src1 < valueIndex ν := by
    rw [hsrc]
    exact (veblen_lt_veblen_iff_right.2 hω_lt).trans_le
      (epsilon_omega_omega_le_valueIndex_nu RnWilken313.presents_rows ν hν)
  refine ⟨hlt.trans (valueIndex_lt_answer ν), ?_⟩
  rw [← RnEncoderCore.idx_lt, valueIndex_encoder]
  exact hlt

/-! ### 5. Conditional exactness under A-R1082's upper witnesses `(U_n)` -/

/-- Under the `n`-th upper witness `(U_n)` of A-R1082 (`n ≥ 1`), `valueIndex (B n) = ε_(ω^n)`,
`root (rows 1) (B n) = ε_(ω^n)`, and `ε_(ω^n)` is its own κ-index (`κ_(ε_(ω^n)) = ε_(ω^n)`). -/
theorem exact_B_of_upper (hR : presents (· ≤ 2) false rows) (n : ℕ) (hn : 1 ≤ n)
    (hUn : rows 1 (ε_ (ω ^ (n : Ord))) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)) ∧
      rows 2 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1)) ∧
      rows 1 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord))) :
    valueIndex (B n) = ε_ (ω ^ (n : Ord)) ∧
      root (rows 1) (B n).1 = ε_ (ω ^ (n : Ord)) ∧
      IsKappaIndex (rows 1) (ε_ (ω ^ (n : Ord))) (ε_ (ω ^ (n : Ord))) := by
  set E := ε_ (ω ^ (n : Ord)) with hE
  have hEpos : 0 < E := Ordinal.epsilon_pos _
  have hlt1 : E < E * ω := by
    simpa using (mul_lt_mul_iff_of_pos_left hEpos).2 (natCast_lt_omega0 1)
  have hlt2 : E * ω < E * (ω + 1) :=
    (mul_lt_mul_iff_of_pos_left hEpos).2 (lt_add_one ω)
  have hBle : (B n).1 ≤ E * (ω + 1) + (n : Ord) :=
    RnWilkenLandmarksSibling.value_le_of_pair hR hlt1 hlt2 n hUn.1 hUn.2.2 hUn.2.1
  have hElt : E < (B n).1 := RnSigmaOmegaOmega.epsilon_omega_pow_lt_sibling hR n hn
  have h1EB : rows 1 E (B n).1 :=
    rowOne_between hR (by decide) hElt.le hBle hUn.1
  have hroot_le : root (rows 1) (B n).1 ≤ E := root_le_of h1EB
  have hidx_le : valueIndex (B n) ≤ E := by
    calc valueIndex (B n) = idxBelow (B n).1 := (idxBelow_eq_valueIndex (B n)).symm
      _ = idxBelow (root (rows 1) (B n).1) := idxBelow_eq_root hR (B n).1
      _ ≤ root (rows 1) (B n).1 := idxBelow_le_val _
      _ ≤ E := hroot_le
  have hidx_ge : E ≤ valueIndex (B n) := epsilon_omega_pow_le_valueIndex_B hR n hn
  have hidx_eq : valueIndex (B n) = E := le_antisymm hidx_le hidx_ge
  have hroot_ge : E ≤ root (rows 1) (B n).1 := by
    calc E = valueIndex (B n) := hidx_eq.symm
      _ = idxBelow (B n).1 := (idxBelow_eq_valueIndex (B n)).symm
      _ = idxBelow (root (rows 1) (B n).1) := idxBelow_eq_root hR (B n).1
      _ ≤ root (rows 1) (B n).1 := idxBelow_le_val _
  have hroot_eq : root (rows 1) (B n).1 = E := le_antisymm hroot_le hroot_ge
  refine ⟨hidx_eq, hroot_eq, ?_⟩
  have hk := isKappaIndex_valueIndex hR (B n)
  rwa [hroot_eq, hidx_eq] at hk

/-- Under `(U₁)` alone (`n = 1`), the order-type continuous encoder sends `src1` (rank `ε_ω`)
to `B 1` (not to `ν`). -/
theorem encoder_src1_eq_B1_of_upper1 (hR : presents (· ≤ 2) false rows)
    (hU1 : rows 1 (ε_ (ω : Ord)) (ε_ (ω : Ord) * (ω + 1) + (1 : Ord)) ∧
      rows 2 (ε_ (ω : Ord) * ω) (ε_ (ω : Ord) * (ω + 1)) ∧
      rows 1 (ε_ (ω : Ord) * ω) (ε_ (ω : Ord) * (ω + 1) + (1 : Ord))) :
    ∃ h : U.t src1 < canonicalAnswer 2, encoder 2 src1 h = B 1 := by
  have hU1' : rows 1 (ε_ (ω ^ ((1 : ℕ) : Ord)))
        (ε_ (ω ^ ((1 : ℕ) : Ord)) * (ω + 1) + ((1 : ℕ) : Ord)) ∧
      rows 2 (ε_ (ω ^ ((1 : ℕ) : Ord)) * ω) (ε_ (ω ^ ((1 : ℕ) : Ord)) * (ω + 1)) ∧
      rows 1 (ε_ (ω ^ ((1 : ℕ) : Ord)) * ω)
        (ε_ (ω ^ ((1 : ℕ) : Ord)) * (ω + 1) + ((1 : ℕ) : Ord)) := by
    simpa [opow_one] using hU1
  have hB1 : valueIndex (B 1) = ε_ (ω : Ord) := by
    simpa [opow_one] using (exact_B_of_upper hR 1 le_rfl hU1').1
  have hdom : U.t src1 < canonicalAnswer 2 := by
    rw [RnLimitIterationSource.first_limitRow_value, ← hB1]
    exact valueIndex_lt_answer (B 1)
  refine ⟨hdom, ?_⟩
  rw [eq_iff_valueIndex_eq, valueIndex_encoder, RnLimitIterationSource.first_limitRow_value, hB1]

/-- Under all upper witnesses `(U_n)` (`n ≥ 1`) of A-R1082, `valueIndex ν = ε_(ω^ω)` and
`κ_(ε_(ω^ω)) = ε_(ω^ω)` (matching Wilken's κ-enumeration). -/
theorem exact_nu_of_upper (hR : presents (· ≤ 2) false rows)
    (hU : ∀ n : ℕ, 1 ≤ n →
      rows 1 (ε_ (ω ^ (n : Ord))) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)) ∧
      rows 2 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1)) ∧
      rows 1 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)))
    (ν : canonicalRange 2)
    (hν : IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val} ν) :
    valueIndex ν = ε_ (ω ^ ω) ∧
      IsKappaIndex (rows 1) (ε_ (ω ^ ω)) (ε_ (ω ^ ω)) := by
  have hσ : RnLimitIterationCode.iterationSup = ε_ (ω ^ ω) :=
    RnSigmaOmegaOmega.sigma_eq_of_upper hR hU
  have hmem : RnSigmaIntervening.value ∈ canonicalRange 2 :=
    ⟨RnSigmaIntervening.code, RnSigmaIntervening.code_pattern, rfl⟩
  have hσ_cb : RnLimitIterationCode.iterationSup < coreBound :=
    (RnSigmaIntervening.iterationSup_lt_value hR).trans
      (canonical_lt_coreBound ⟨_, hmem⟩)
  have hν_val : IsLeast {w | w ∈ canonicalRange 2 ∧ RnLimitIterationCode.iterationSup < w} ν.1 :=
    ⟨⟨ν.2, hν.1⟩, fun w hw => hν.2 (show (⟨w, hw.1⟩ : canonicalRange 2) ∈ _ from hw.2)⟩
  obtain ⟨hroot, hkap⟩ :=
    limit_isKappaIndex hR (RnHardWallSigma.iterationSup_isLimitOfHardWalls hR) hσ_cb ν hν_val
  have hidx_le : valueIndex ν ≤ ε_ (ω ^ ω) := by
    calc valueIndex ν = idxBelow ν.1 := (idxBelow_eq_valueIndex ν).symm
      _ = idxBelow (root (rows 1) ν.1) := idxBelow_eq_root hR ν.1
      _ ≤ root (rows 1) ν.1 := idxBelow_le_val _
      _ = ε_ (ω ^ ω) := hroot.trans hσ
  have hidx_eq : valueIndex ν = ε_ (ω ^ ω) :=
    le_antisymm hidx_le (epsilon_omega_omega_le_valueIndex_nu hR ν hν)
  refine ⟨hidx_eq, ?_⟩
  rwa [hσ, hidx_eq] at hkap

end LogicUnity.CrossRepo.RnIndexOmegaOmega

#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.idxBelow_lt_of_lt_root
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.rank_idx
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.epsilon_dvd_idxBelow
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.epsilon_le_idxBelow
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.epsilon_omega_pow_le_idxBelow
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.epsilon_omega_pow_le_valueIndex_B
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.epsilon_omega_omega_le_valueIndex_nu
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.epsilon_omega_omega_lt_canonicalAnswer
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.epsilon_omega_omega_lt_unmarkedOrderType
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.encoder_defined_le_epsilon_omega_omega
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.epsilon_lt_valueIndex_B
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.encoder_iteration_lt_B
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.not_encoder_extends_all
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.encoder_src1_lt_nu
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.exact_B_of_upper
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.encoder_src1_eq_B1_of_upper1
#print axioms LogicUnity.CrossRepo.RnIndexOmegaOmega.exact_nu_of_upper
