import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking
import LogicUnity.CrossRepo.RnEncoderRawBLP
import R1Calculator.Correctness

/-!
# Carlson (2016) Structural Properties of `R₂`, Part I (§§4, 5, 7, 8):
# Main Structural Lemma, First & Second Recurrence Theorems for `≤₁`,
# Epsilon Characterization, Small-Interval Recurrence, and Candidate A Corollaries

Formalizes unconditionally from `presents (· ≤ 2) false rows` the core structural
theorems of Timothy J. Carlson, *Structural Properties of `R₂`, Part I* (2016),
for `ρ = 1` (pure `R₂`), with zero `sorry`, zero `native_decide`, and standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **§4 Main Structural Lemma (`mainStructuralLemma`, `min1_shift_iff`):**
   If `[0, α] ≰₂ [α + 1, α + γ)`, then `ξ ↦ α + ξ` is a `{≤, rows 1, rows 2}`-isomorphism
   `[1, γ] ≅ [α + 1, α + γ]`. Globally, for every `κ ∈ Min1 (rows 1)`,
   `rows k (κ + a) (κ + b) ↔ rows k a b` for all `1 ≤ a ≤ b` and `k ∈ {1, 2}`.
2. **§5 First Recurrence Theorem for `≤₁` & Additive Indecomposability (`firstRecurrence_iso`,
   `kappaVal_add_indecomp_iff`):**
   `ξ ↦ lh(κ_α) + ξ` is an exact `{≤, rows 1, rows 2}`-isomorphism `I_β ≅ I_{α + β}`,
   and for `0 < α < canonicalAnswer 2`, `κ_α` is additively indecomposable iff `α` is.
3. **§7 Lemma 7.1, Second Recurrence Theorem for `≤₁` (`secondRecurrence_lhVal`),
   & Corollaries 7.3–7.4 (`lhVal_add_opow`, `kappaVal_rowOne_double_iff_epsilon`,
   `canonicalAnswer_two_epsilon`):**
   - `lh(κ_{ω^β}) = κ_{ω^β} + lh(κ_β)` and `(κ_{ω^β}, lh(κ_{ω^β})] ≅ (0, lh(κ_β)]`
     for all `ω^β < canonicalAnswer 2`.
   - `lh(κ_{γ + ω^β}) = κ_{γ + ω^β} + lh(κ_β)` for all `γ + ω^β < canonicalAnswer 2`.
   - For `0 < α < canonicalAnswer 2`, `rows 1 (κ_α) (κ_α + κ_α) ↔ ω^α = α`, and
     `ω^α = α → κ_α * ω ≤ lh(κ_α)`.
   - `ω ^ (canonicalAnswer 2) = canonicalAnswer 2` (`canonicalAnswer 2` is an epsilon number).
4. **§8 Theorem 8.1 (Recurrence Theorem for Small Intervals) & Corollary 8.2
   (`smallInterval_recurrence`, `lhVal_decomp_mul_add_lhVal`):**
   - For infinite additively indecomposable `α < canonicalAnswer 2` and `κ_α ∣ δ`,
     `[0, δ] ≰₂ [δ + 1, δ + κ_α)` and `[1, κ_α] ≅ [δ + 1, δ + κ_α]`.
   - For every `0 < α < canonicalAnswer 2`, `∃ δ, ∃ β < α, lh(κ_α) = κ_α * δ + lh(κ_β)`.
5. **Closed-form calibrations, `R1Calculator` `< ε₀` checks (`by decide`), and
   Candidate A `Roots` / `HasValueRaw` consequences.**
-/

namespace LogicUnity.CrossRepo.RnCarlsonRecurrence

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 (canonicalAnswer canonicalRange)
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnSerialCalibration
  (Mx ev SameType sameType_of_rows eval_congr eval_congr_eq definable
   HardWall rows_le rows2_rows1 rows_refl hardWall_zero
   push_lt push_ge SigEq SigEq2 sigEq_of_two two_of_sigEq
   shift_iff shift_row lt_add_pos sub_lt_of_lt_add' diag diag_scope ev_diag tbl)
open LogicUnity.CrossRepo.RnFirstPairWitness (push sigma_two)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking (not_rowTwo_of_min1)
open LogicUnity.CrossRepo.RnUnmarkedCore313
  (unmarkedMaxima mem_unmarkedMaxima_iff_carlsonHardWall
   mem_unmarkedMaxima_iff_wilkenHardWall isominimal_filter_le_of_hardWall
   encodeFinset pattern_encodeFinset value_encodeFinset_of_isominimal)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
  (canonicalAnswer_two_add_indecomp canonicalAnswer_two_eq_unmarkedOrderType)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_min1_of coreBound_rowOne_all)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Carlson §4: The Main Structural Lemma (`ρ = 1`) -/

section MainStructuralLemma

variable {rows : Rows}

/-- `[0, α] ≰₂ [α + 1, α + γ)`: no ordinal `u ≤ α` reaches any ordinal `y ∈ (α, α + γ)`
in row 2. -/
def NoRow2Across (rows : Rows) (α γ : O) : Prop :=
  ∀ u ≤ α, ∀ y, α < y → y < α + γ → ¬ rows 2 u y

/-- The shift `ξ ↦ α + ξ` is a `{rows 1, rows 2}`-isomorphism on `[1, γ)` (all positive
offsets strictly below `γ`). -/
def ShiftBelow1 (rows : Rows) (α γ : O) : Prop :=
  ∀ a b, 0 < a → a ≤ b → b < γ →
    (rows 1 (α + a) (α + b) ↔ rows 1 a b) ∧ (rows 2 (α + a) (α + b) ↔ rows 2 a b)

theorem ShiftBelow1.row {α γ : O} (hS : ShiftBelow1 rows α γ) {k : ℕ} (hk : k = 1 ∨ k = 2)
    {a b : O} (ha : 0 < a) (hab : a ≤ b) (hb : b < γ) :
    rows k (α + a) (α + b) ↔ rows k a b := by
  rcases hk with rfl | rfl
  · exact (hS a b ha hab hb).1
  · exact (hS a b ha hab hb).2

/-- **Key Claim 1 (Constant `rows 1` across `α` on `[α + a, α + γ)`):**
If `rows 1 a γ` with `0 < a < γ` and `ShiftBelow1 rows α γ`, then for every `u ≤ α` and
every `y ∈ [α + a, α + γ)`, `rows 1 u y ↔ rows 1 u (α + a)`. -/
private theorem rowOne_across_const (hR : presents (· ≤ 2) false rows) {α a γ : O}
    (hS : ShiftBelow1 rows α γ) (ha : 0 < a) (h1 : rows 1 a γ)
    {u y : O} (hu : u ≤ α) (hay : α + a ≤ y) (hyγ : y < α + γ) :
    rows 1 u y ↔ rows 1 u (α + a) := by
  constructor
  · intro huy
    exact (laws hR).between huy (hu.trans le_self_add) hay
  · intro hua
    by_contra hnuy
    have hbdd : BoundedReach (rows 1) u := ⟨y, hu.trans_lt (lt_add_pos α ha |>.trans_le hay), hnuy⟩
    obtain ⟨H, hH⟩ := exists_isLh (laws hR) (closed hR) hbdd
    have haH : α + a ≤ H := hH.2 hua
    have hHy : H < y := by
      by_contra hge
      exact hnuy ((laws hR).between hH.1 (hu.trans (le_self_add.trans hay)) (not_lt.1 hge))
    have hH1y : H + 1 ≤ y := Order.add_one_le_of_lt hHy
    have hαH : α ≤ H := le_self_add.trans haH
    set h := H - α with hh_def
    have hαh : α + h = H := Ordinal.add_sub_cancel_of_le hαH
    have hah : a ≤ h := (add_le_add_iff_left α).1 (by rwa [hαh])
    have hh1γ : h + 1 < γ := by
      apply (add_lt_add_iff_left α).1
      rw [← add_assoc, hαh]
      exact hH1y.trans_lt hyγ
    have hnot : ¬ rows 1 (α + a) (α + (h + 1)) := by
      intro hr
      rw [← add_assoc, hαh] at hr
      have huH1 : rows 1 u (H + 1) := (laws hR).trans hua hr
      exact (lt_add_one H).not_ge (hH.2 huH1)
    have hnot' : ¬ rows 1 a (h + 1) :=
      fun hr => hnot ((hS.row (Or.inl rfl) ha (hah.trans le_self_add) hh1γ).2 hr)
    exact hnot' ((laws hR).between h1 (hah.trans le_self_add) hh1γ.le)

/-- **Pseudo-hard-wall `M < α + a`:**
There exists `m₀ < a` (with `M = α + m₀`) such that:
1. For every `u ≤ α` with `¬ rows 1 u (α + a)` and every `z > M`, `¬ rows 1 u z`.
2. For every `w ∈ (α, M]` and every `z > M`, `¬ rows 1 w z`. -/
private theorem exists_pseudoWall (hR : presents (· ≤ 2) false rows) {α a : O} (ha : 0 < a) :
    ∃ m₀ < a,
      (∀ u ≤ α, ¬ rows 1 u (α + a) → ∀ z, α + m₀ < z → ¬ rows 1 u z) ∧
      (∀ w, α < w → w ≤ α + m₀ → ∀ z, α + m₀ < z → ¬ rows 1 w z) := by
  let U : Set O := {u | u ≤ α ∧ ¬ rows 1 u (α + a) ∧ ∃ z, α < z ∧ rows 1 u z}
  by_cases hU : U.Nonempty
  · let u₀ := sInf U
    have hu₀ : u₀ ∈ U := csInf_mem hU
    have hbdd : BoundedReach (rows 1) u₀ :=
      ⟨α + a, hu₀.1.trans_lt (lt_add_pos α ha), hu₀.2.1⟩
    obtain ⟨M, hM⟩ := exists_isLh (laws hR) (closed hR) hbdd
    have hαM : α < M := by
      obtain ⟨z, hαz, huz⟩ := hu₀.2.2
      exact hαz.trans_le (hM.2 huz)
    have hMa : M < α + a := by
      by_contra hge
      exact hu₀.2.1 ((laws hR).between hM.1 (hu₀.1.trans le_self_add) (not_lt.1 hge))
    refine ⟨M - α, sub_lt_of_lt_add' hαM.le hMa, ?_, ?_⟩
    · rw [Ordinal.add_sub_cancel_of_le hαM.le]
      intro u hu hnu z hMz huz
      have huU : u ∈ U := ⟨hu, hnu, z, hαM.trans hMz, huz⟩
      have hu₀u : u₀ ≤ u := csInf_le (OrderBot.bddBelow U) huU
      have hr0u : rows 1 u₀ u := (laws hR).between hM.1 hu₀u (hu.trans hαM.le)
      have hr0z : rows 1 u₀ z := (laws hR).trans hr0u huz
      exact hMz.not_ge (hM.2 hr0z)
    · rw [Ordinal.add_sub_cancel_of_le hαM.le]
      intro w hαw hwM z hMz hwz
      have hr0w : rows 1 u₀ w := (laws hR).between hM.1 (hu₀.1.trans hαw.le) hwM
      have hr0z : rows 1 u₀ z := (laws hR).trans hr0w hwz
      exact hMz.not_ge (hM.2 hr0z)
  · refine ⟨0, ha, ?_, ?_⟩
    · rw [add_zero]
      intro u hu hnu z hαz huz
      exact hU ⟨u, hu, hnu, z, hαz, huz⟩
    · rw [add_zero]
      intro w hαw hwα
      exact (hαw.not_ge hwα).elim

/-- **Atoms across a pseudo-hard-wall `M = α + m₀`:**
Slots frozen at or below `M` and slots shifted strictly above `M` (`α + w i` with `m₀ < w i < γ`)
have the same atomic `{≤, rows 1, rows 2}`-type whenever the offsets `w, w'` do. -/
private theorem sameType_shift_pseudoWall (hR : presents (· ≤ 2) false rows)
    {α a γ m₀ : O} (hN2 : NoRow2Across rows α γ) (hS : ShiftBelow1 rows α γ)
    (ha : 0 < a) (h1 : rows 1 a γ)
    (hPW1 : ∀ u ≤ α, ¬ rows 1 u (α + a) → ∀ z, α + m₀ < z → ¬ rows 1 u z)
    (hPW2 : ∀ w, α < w → w ≤ α + m₀ → ∀ z, α + m₀ < z → ¬ rows 1 w z)
    {N : ℕ} {E E' w w' : ℕ → O} (Mask : ℕ → Prop)
    (hE : ∀ i < N, (Mask i → E i = E' i ∧ E i ≤ α + m₀) ∧
      (¬ Mask i → E i = α + w i ∧ E' i = α + w' i))
    (hw : ∀ i < N, ¬ Mask i → m₀ < w i ∧ w i < γ)
    (hw' : ∀ i < N, ¬ Mask i → m₀ < w' i ∧ w' i < γ)
    (hT : SameType rows N w w') :
    SameType rows N E E' := by
  have h1_const : ∀ u ≤ α + m₀, ∀ z, α + m₀ < z → z < α + γ →
      (rows 1 u z ↔ (u ≤ α ∧ rows 1 u (α + a))) := by
    intro u huM z hMz hzγ
    rcases le_or_gt u α with huα | hαu
    · simp only [huα, true_and]
      by_cases hua : rows 1 u (α + a)
      · refine iff_of_true ?_ hua
        rcases le_or_gt z (α + a) with hza | haz
        · exact (laws hR).between hua (huα.trans (le_self_add.trans hMz.le)) hza
        · exact (rowOne_across_const hR hS ha h1 huα haz.le hzγ).2 hua
      · exact iff_of_false (hPW1 u huα hua z hMz) hua
    · exact iff_of_false (hPW2 u hαu huM z hMz) (fun h => hαu.not_ge h.1)
  have h2_false : ∀ u ≤ α + m₀, ∀ z, α + m₀ < z → z < α + γ → ¬ rows 2 u z := by
    intro u huM z hMz hzγ h2
    rcases le_or_gt u α with huα | hαu
    · exact hN2 u huα z (le_self_add.trans_lt hMz) hzγ h2
    · exact hPW2 u hαu huM z hMz (rows2_rows1 hR h2)
  apply sameType_of_rows
  intro i hi j hj
  by_cases hMi : Mask i <;> by_cases hMj : Mask j
  · obtain ⟨ei, -⟩ := (hE i hi).1 hMi
    obtain ⟨ej, -⟩ := (hE j hj).1 hMj
    rw [ei, ej]
    exact ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
  · obtain ⟨ei, hiM⟩ := (hE i hi).1 hMi
    obtain ⟨ej, ej'⟩ := (hE j hj).2 hMj
    obtain ⟨hwj1, hwj2⟩ := hw j hj hMj
    obtain ⟨hwj1', hwj2'⟩ := hw' j hj hMj
    have hlt : α + m₀ < E j := by rw [ej]; exact (add_lt_add_iff_left α).2 hwj1
    have hlt' : α + m₀ < E' j := by rw [ej']; exact (add_lt_add_iff_left α).2 hwj1'
    have hγj : E j < α + γ := by rw [ej]; exact (add_lt_add_iff_left α).2 hwj2
    have hγj' : E' j < α + γ := by rw [ej']; exact (add_lt_add_iff_left α).2 hwj2'
    have hiM' : E' i ≤ α + m₀ := ei ▸ hiM
    refine ⟨iff_of_true (hiM.trans hlt.le) (hiM'.trans hlt'.le), fun k hk => ?_⟩
    rcases hk with rfl | rfl
    · rw [h1_const _ hiM _ hlt hγj, h1_const _ hiM' _ hlt' hγj', ei]
    · exact iff_of_false (h2_false _ hiM _ hlt hγj) (h2_false _ hiM' _ hlt' hγj')
  · obtain ⟨ei, ei'⟩ := (hE i hi).2 hMi
    obtain ⟨ej, hjM⟩ := (hE j hj).1 hMj
    obtain ⟨hwi1, _⟩ := hw i hi hMi
    obtain ⟨hwi1', _⟩ := hw' i hi hMi
    have hlt : E j < E i := hjM.trans_lt (by rw [ei]; exact (add_lt_add_iff_left α).2 hwi1)
    have hlt' : E' j < E' i :=
      (ej ▸ hjM).trans_lt (by rw [ei']; exact (add_lt_add_iff_left α).2 hwi1')
    refine ⟨iff_of_false (not_le.2 hlt) (not_le.2 hlt'), fun k hk => ?_⟩
    exact iff_of_false (fun h => not_le.2 hlt (rows_le hR (by omega) h))
      (fun h => not_le.2 hlt' (rows_le hR (by omega) h))
  · obtain ⟨ei, ei'⟩ := (hE i hi).2 hMi
    obtain ⟨ej, ej'⟩ := (hE j hj).2 hMj
    obtain ⟨hwi1, hwi2⟩ := hw i hi hMi
    obtain ⟨hwi1', hwi2'⟩ := hw' i hi hMi
    obtain ⟨hwj1, hwj2⟩ := hw j hj hMj
    obtain ⟨hwj1', hwj2'⟩ := hw' j hj hMj
    rw [ei, ei', ej, ej', add_le_add_iff_left, add_le_add_iff_left]
    refine ⟨(hT i hi j hj).1, fun k hk => ?_⟩
    by_cases hle : w i ≤ w j
    · have hle' : w' i ≤ w' j := (hT i hi j hj).1.1 hle
      rw [hS.row hk (zero_le.trans_lt hwi1) hle hwj2,
        hS.row hk (zero_le.trans_lt hwi1') hle' hwj2']
      exact hT.row hi hj hk
    · have hle' : ¬ w' i ≤ w' j := fun h => hle ((hT i hi j hj).1.2 h)
      exact iff_of_false
        (fun h => hle ((add_le_add_iff_left α).1 (rows_le hR (by omega) h)))
        (fun h => hle' ((add_le_add_iff_left α).1 (rows_le hR (by omega) h)))

/-- **Lift across a pseudo-hard-wall `M = α + m₀`:**
Transfers any two-block `Σ₂` (or `Σ₁` when `m2 = 0`) statement from `α + γ₁` to `α + γ₂`
using the corresponding transfer on offsets from `γ₁` to `γ₂`. -/
private theorem lift2_pseudo (hR : presents (· ≤ 2) false rows)
    {α a γ γ₁ γ₂ m₀ : O}
    (hN2 : NoRow2Across rows α γ) (hS : ShiftBelow1 rows α γ)
    (ha : 0 < a) (haγ : a < γ) (h1 : rows 1 a γ)
    (hm₀ : m₀ < a)
    (hPW1 : ∀ u ≤ α, ¬ rows 1 u (α + a) → ∀ z, α + m₀ < z → ¬ rows 1 u z)
    (hPW2 : ∀ w, α < w → w ≤ α + m₀ → ∀ z, α + m₀ < z → ¬ rows 1 w z)
    (h1a : a ≤ γ₁) (h1γ : γ₁ ≤ γ) (h2a : a ≤ γ₂) (h2γ : γ₂ ≤ γ)
    {m1 m2 n : ℕ}
    (hT : ∀ χ : Mx, χ.inScope (m2 + (m1 + (n + 1))) → ∀ u : ℕ → O, (∀ i < n + 1, u i < a) →
      sigma rows (· ≤ 2) false γ₁ χ [m1, m2] u → sigma rows (· ≤ 2) false γ₂ χ [m1, m2] u)
    (p : Mx) (hs : p.inScope (m2 + (m1 + n))) (v : ℕ → O) (hv : ∀ i < n, v i < α + a) :
    sigma rows (· ≤ 2) false (α + γ₁) p [m1, m2] v →
      sigma rows (· ≤ 2) false (α + γ₂) p [m1, m2] v := by
  rw [RnFirstPairWitness.sigma_two, RnFirstPairWitness.sigma_two]
  rintro ⟨x, hx, hall⟩
  set N := m2 + (m1 + (n + 1)) with hN_def
  let vs : ℕ → O := fun i => if i < n then (if v i ≤ α + m₀ then m₀ else v i - α) else m₀
  let E0 : ℕ → O := RnFirstPairWitness.push m1 x v
  let env : (Fin m2 → Prop) → (Fin m2 → O) → (ℕ → O) → ℕ → O := fun Sy yl w =>
    RnFirstPairWitness.push m2 (fun t => if Sy t then yl t else α + w t.val)
      (fun i => if E0 i ≤ α + m₀ then E0 i else α + w (m2 + i))
  let Θ : (ℕ → O) → Prop := fun w =>
    (∀ t : Fin m1, ¬ x t ≤ α + m₀ → m₀ < w (m2 + t.val)) ∧
    ∀ (Sy : Fin m2 → Prop) (yl : Fin m2 → O),
      (∀ t, Sy t → yl t ≤ α + m₀) →
      (∀ t, ¬ Sy t → m₀ < w t.val) →
      ev rows p (env Sy yl w)
  let D : Set (ℕ → O) :=
    {w | (∀ i < N, w i < γ) ∧ ∀ i < n + 1, w (m2 + (m1 + i)) = vs i}
  have hvs_gt : ∀ i < n, ¬ v i ≤ α + m₀ → m₀ < vs i := by
    intro i hi hgt
    simp only [vs, if_pos hi, if_neg hgt]
    apply (add_lt_add_iff_left α).1
    rw [Ordinal.add_sub_cancel_of_le (le_self_add.trans (le_of_not_ge hgt))]
    exact lt_of_not_ge hgt
  have hinv : ∀ u ∈ D, ∀ w ∈ D, SameType rows N u w → (Θ u ↔ Θ w) := by
    intro u hu w hw hT'
    have hu_m0 : u (m2 + (m1 + n)) = m₀ := by rw [hu.2 n (by omega)]; simp [vs]
    have hw_m0 : w (m2 + (m1 + n)) = m₀ := by rw [hw.2 n (by omega)]; simp [vs]
    have hgt_iff : ∀ i < N, (m₀ < u i ↔ m₀ < w i) := by
      intro i hi
      have hle := (hT' i hi (m2 + (m1 + n)) (by omega)).1
      rw [hu_m0, hw_m0] at hle
      exact not_le.symm.trans ((not_congr hle).trans not_le)
    have hconj1 : (∀ t : Fin m1, ¬ x t ≤ α + m₀ → m₀ < u (m2 + t.val)) ↔
        (∀ t : Fin m1, ¬ x t ≤ α + m₀ → m₀ < w (m2 + t.val)) :=
      forall_congr' fun t => imp_congr_right fun _ => hgt_iff (m2 + t.val) (by omega)
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [← hconj1]
    refine and_congr_right fun hxu => ?_
    have hxw : ∀ t : Fin m1, ¬ x t ≤ α + m₀ → m₀ < w (m2 + t.val) := hconj1.1 hxu
    refine forall_congr' fun Sy => forall_congr' fun yl => imp_congr_right fun hyl => ?_
    have hgy : (∀ t, ¬ Sy t → m₀ < u t.val) ↔ (∀ t, ¬ Sy t → m₀ < w t.val) :=
      forall_congr' fun t => imp_congr_right fun _ => hgt_iff t.val (by omega)
    rw [← hgy]
    refine imp_congr_right fun hyu => ?_
    have hyw : ∀ t, ¬ Sy t → m₀ < w t.val := hgy.1 hyu
    apply eval_congr hR p _ _ _ hs
    refine sameType_shift_pseudoWall hR hN2 hS ha h1 hPW1 hPW2 (N := m2 + (m1 + n))
      (fun i => if h : i < m2 then Sy ⟨i, h⟩ else E0 (i - m2) ≤ α + m₀)
      ?_ ?_ ?_ (hT'.mono (by omega))
    · intro i hi
      by_cases him : i < m2
      · simp only [him, dite_true, env, push_lt _ _ him]
        exact ⟨fun hSy => by simp [hSy, hyl _ hSy], fun hSy => by simp [hSy]⟩
      · have hge : m2 ≤ i := by omega
        have e : m2 + (i - m2) = i := by omega
        simp only [him, dite_false, env, push_ge _ _ hge, e]
        exact ⟨fun hl => by simp [hl], fun hl => by simp [hl]⟩
    · intro i hi hM
      refine ⟨?_, hu.1 i (by omega)⟩
      by_cases him : i < m2
      · simp only [him, dite_true] at hM
        exact hyu ⟨i, him⟩ hM
      · simp only [him, dite_false] at hM
        by_cases h1' : i - m2 < m1
        · have heq : E0 (i - m2) = x ⟨i - m2, h1'⟩ := push_lt x v h1'
          rw [heq] at hM
          have e : m2 + (i - m2) = i := by omega
          simpa only [e] using hxu ⟨i - m2, h1'⟩ hM
        · have hge1 : m1 ≤ i - m2 := by omega
          have hk : i - m2 - m1 < n := by omega
          have heq : E0 (i - m2) = v (i - m2 - m1) := push_ge x v hge1
          rw [heq] at hM
          have e : m2 + (m1 + (i - m2 - m1)) = i := by omega
          rw [← e, hu.2 (i - m2 - m1) (by omega)]
          exact hvs_gt (i - m2 - m1) hk hM
    · intro i hi hM
      refine ⟨?_, hw.1 i (by omega)⟩
      by_cases him : i < m2
      · simp only [him, dite_true] at hM
        exact hyw ⟨i, him⟩ hM
      · simp only [him, dite_false] at hM
        by_cases h1' : i - m2 < m1
        · have heq : E0 (i - m2) = x ⟨i - m2, h1'⟩ := push_lt x v h1'
          rw [heq] at hM
          have e : m2 + (i - m2) = i := by omega
          simpa only [e] using hxw ⟨i - m2, h1'⟩ hM
        · have hge1 : m1 ≤ i - m2 := by omega
          have hk : i - m2 - m1 < n := by omega
          have heq : E0 (i - m2) = v (i - m2 - m1) := push_ge x v hge1
          rw [heq] at hM
          have e : m2 + (m1 + (i - m2 - m1)) = i := by omega
          rw [← e, hw.2 (i - m2 - m1) (by omega)]
          exact hvs_gt (i - m2 - m1) hk hM
  obtain ⟨χ, hχs, hχ⟩ := definable (rows := rows) (show 0 < N by omega) D Θ hinv
  have hagree : ∀ (Sy : Fin m2 → Prop) (yl : Fin m2 → O) (Y : Fin m2 → O)
      (X' : Fin m1 → O), ∀ i < m2 + (m1 + n),
      env Sy yl (push m2 Y (push m1 X' vs)) i =
        push m2 (fun t => if Sy t then yl t else α + Y t)
          (push m1 (fun t => if x t ≤ α + m₀ then x t else α + X' t) v) i := by
    intro Sy yl Y X' i hi
    by_cases h2' : i < m2
    · simp only [env, push_lt _ _ h2']
    · have hge : m2 ≤ i := by omega
      simp only [env, push_ge _ _ hge]
      have e : m2 + (i - m2) = i := by omega
      rw [e, push_ge _ _ hge]
      by_cases h1' : i - m2 < m1
      · simp only [E0, push_lt _ _ h1']
      · have hge1 : m1 ≤ i - m2 := by omega
        have hs' : i - m2 - m1 < n := by omega
        simp only [E0, push_ge _ _ hge1, vs, if_pos hs']
        by_cases hvl : v (i - m2 - m1) ≤ α + m₀
        · simp only [if_pos hvl]
        · simp only [if_neg hvl]
          exact Ordinal.add_sub_cancel_of_le (le_self_add.trans (le_of_not_ge hvl))
  let X : Fin m1 → O := fun t => if x t ≤ α + m₀ then m₀ else x t - α
  have hXlt : ∀ t, X t < γ₁ := by
    intro t
    by_cases h : x t ≤ α + m₀
    · simp only [X, if_pos h]
      exact hm₀.trans_le h1a
    · simp only [X, if_neg h]
      exact sub_lt_of_lt_add' (le_self_add.trans (le_of_not_ge h)) (hx t)
  have hvs : ∀ i < n + 1, vs i < a := by
    intro i hi
    by_cases hin : i < n
    · simp only [vs, if_pos hin]
      by_cases hvl : v i ≤ α + m₀
      · simp only [if_pos hvl]; exact hm₀
      · simp only [if_neg hvl]
        exact sub_lt_of_lt_add' (le_self_add.trans (le_of_not_ge hvl)) (hv i hin)
    · simp only [vs, if_neg hin]; exact hm₀
  have hmemD : ∀ (Y : Fin m2 → O) (X' : Fin m1 → O), (∀ t, Y t < γ) → (∀ t, X' t < γ) →
      push m2 Y (push m1 X' vs) ∈ D := by
    intro Y X' hY hX'
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h2' : i < m2
      · rw [push_lt _ _ h2']; exact hY _
      · rw [push_ge _ _ (by omega)]
        by_cases h1' : i - m2 < m1
        · rw [push_lt _ _ h1']; exact hX' _
        · rw [push_ge _ _ (by omega)]
          exact (hvs _ (by omega)).trans haγ
    · rw [push_ge _ _ (by omega), show m2 + (m1 + i) - m2 = m1 + i by omega,
        push_ge _ _ (by omega), show m1 + i - m1 = i by omega]
  have hxX : (fun t => if x t ≤ α + m₀ then x t else α + X t) = x := by
    funext t
    by_cases h : x t ≤ α + m₀
    · simp only [if_pos h]
    · simp only [X, if_neg h]
      exact Ordinal.add_sub_cancel_of_le (le_self_add.trans (le_of_not_ge h))
  have hstart : sigma rows (· ≤ 2) false γ₁ χ [m1, m2] vs := by
    rw [RnFirstPairWitness.sigma_two]
    refine ⟨X, hXlt, fun Y hY => ?_⟩
    refine (hχ _ (hmemD Y X (fun t => (hY t).trans_le h1γ)
      (fun t => (hXlt t).trans_le h1γ))).2 ?_
    refine ⟨fun t ht => ?_, fun Sy yl hyl _ => ?_⟩
    · rw [push_ge _ _ (by omega), show m2 + t.val - m2 = t.val by omega, push_lt _ _ t.isLt]
      simp only [X, if_neg ht]
      apply (add_lt_add_iff_left α).1
      rw [Ordinal.add_sub_cancel_of_le (le_self_add.trans (le_of_not_ge ht))]
      exact lt_of_not_ge ht
    · refine (eval_congr_eq hR p hs (hagree Sy yl Y X)).2 ?_
      rw [hxX]
      apply hall
      intro t
      by_cases hSy : Sy t
      · simp only [if_pos hSy]
        exact (hyl t hSy).trans_lt ((add_lt_add_iff_left α).2 (hm₀.trans_le h1a))
      · simp only [if_neg hSy]
        exact (add_lt_add_iff_left α).2 (hY t)
  obtain ⟨X', hX', hall'⟩ := (RnFirstPairWitness.sigma_two _ _ _ _ _ _ _ _).1 (hT χ hχs vs hvs hstart)
  have hX'_gt : ∀ t : Fin m1, ¬ x t ≤ α + m₀ → m₀ < X' t := by
    have hY0 : ∀ _t : Fin m2, m₀ < γ₂ := fun _ => hm₀.trans_le h2a
    have hΘ0 := (hχ _ (hmemD (fun _ => m₀) X' (fun _ => hm₀.trans haγ)
      (fun t => (hX' t).trans_le h2γ))).1 (hall' (fun _ => m₀) hY0)
    intro t ht
    have h1' := hΘ0.1 t ht
    rwa [push_ge _ _ (by omega), show m2 + t.val - m2 = t.val by omega, push_lt _ _ t.isLt] at h1'
  refine ⟨fun t => if x t ≤ α + m₀ then x t else α + X' t, ?_, ?_⟩
  · intro t
    by_cases h : x t ≤ α + m₀
    · simp only [if_pos h]
      exact h.trans_lt ((add_lt_add_iff_left α).2 (hm₀.trans_le h2a))
    · simp only [if_neg h]
      exact (add_lt_add_iff_left α).2 (hX' t)
  · intro y hy
    let Y : Fin m2 → O := fun t => if y t ≤ α + m₀ then m₀ else y t - α
    have hYlt : ∀ t, Y t < γ₂ := by
      intro t
      by_cases h : y t ≤ α + m₀
      · simp only [Y, if_pos h]; exact hm₀.trans_le h2a
      · simp only [Y, if_neg h]
        exact sub_lt_of_lt_add' (le_self_add.trans (le_of_not_ge h)) (hy t)
    have hΘ := (hχ _ (hmemD Y X' (fun t => (hYlt t).trans_le h2γ)
      (fun t => (hX' t).trans_le h2γ))).1 (hall' Y hYlt)
    have hp := hΘ.2 (fun t => y t ≤ α + m₀) y (fun _ h => h) (fun t ht => by
      rw [push_lt _ _ t.isLt]
      simp only [Y, if_neg ht]
      apply (add_lt_add_iff_left α).1
      rw [Ordinal.add_sub_cancel_of_le (le_self_add.trans (le_of_not_ge ht))]
      exact lt_of_not_ge ht)
    replace hp := (eval_congr_eq hR p hs (hagree _ y Y X')).1 hp
    have hyY : (fun t => if y t ≤ α + m₀ then y t else α + Y t) = y := by
      funext t
      by_cases h : y t ≤ α + m₀
      · simp only [if_pos h]
      · simp only [Y, if_neg h]
        exact Ordinal.add_sub_cancel_of_le (le_self_add.trans (le_of_not_ge h))
    rwa [hyY] at hp

/-- **Atoms back across `α` (using `ShiftBelow1`):**
Points in `[α, α + γ)` with the same atomic type (and agreeing on which slots equal `α`)
have offsets in `[0, γ)` with the same atomic type. -/
private theorem sameType_unshift1 (hR : presents (· ≤ 2) false rows) {α γ : O}
    (hS : ShiftBelow1 rows α γ) {N : ℕ} {E E' : ℕ → O}
    (hE : ∀ i < N, α ≤ E i ∧ E i < α + γ) (hE' : ∀ i < N, α ≤ E' i ∧ E' i < α + γ)
    (hz : ∀ i < N, E i = α ↔ E' i = α)
    (hT : SameType rows N E E') :
    SameType rows N (fun i => E i - α) (fun i => E' i - α) := by
  have hrec : ∀ {F : ℕ → O}, (∀ i < N, α ≤ F i ∧ F i < α + γ) → ∀ i < N,
      α + (F i - α) = F i ∧ F i - α < γ := fun hF i hi =>
    ⟨Ordinal.add_sub_cancel_of_le (hF i hi).1, sub_lt_of_lt_add' (hF i hi).1 (hF i hi).2⟩
  have hzero_iff : ∀ {F : ℕ → O}, (∀ i < N, α ≤ F i ∧ F i < α + γ) → ∀ i < N,
      F i - α = 0 ↔ F i = α := fun hF i hi => by
    constructor
    · intro h0; have := (hrec hF i hi).1; rw [h0, add_zero] at this; exact this.symm
    · intro hα; rw [hα, Ordinal.sub_self]
  apply sameType_of_rows
  intro i hi j hj
  obtain ⟨ei, bi⟩ := hrec hE i hi
  obtain ⟨ej, bj⟩ := hrec hE j hj
  obtain ⟨ei', bi'⟩ := hrec hE' i hi
  obtain ⟨ej', bj'⟩ := hrec hE' j hj
  have hle_iff : E i - α ≤ E j - α ↔ E' i - α ≤ E' j - α :=
    calc E i - α ≤ E j - α ↔ α + (E i - α) ≤ α + (E j - α) := (add_le_add_iff_left α).symm
      _ ↔ E i ≤ E j := by rw [ei, ej]
      _ ↔ E' i ≤ E' j := (hT i hi j hj).1
      _ ↔ α + (E' i - α) ≤ α + (E' j - α) := by rw [ei', ej']
      _ ↔ E' i - α ≤ E' j - α := add_le_add_iff_left α
  refine ⟨hle_iff, fun k hk => ?_⟩
  by_cases h0i : E i - α = 0
  · have h0i' : E' i - α = 0 := (hzero_iff hE' i hi).2 ((hz i hi).1 ((hzero_iff hE i hi).1 h0i))
    by_cases h0j : E j - α = 0
    · have h0j' : E' j - α = 0 := (hzero_iff hE' j hj).2 ((hz j hj).1 ((hzero_iff hE j hj).1 h0j))
      rw [h0i, h0j, h0i', h0j']
    · have h0j' : E' j - α ≠ 0 := fun h =>
        h0j ((hzero_iff hE j hj).2 ((hz j hj).2 ((hzero_iff hE' j hj).1 h)))
      rw [h0i, h0i']
      exact iff_of_false
        ((hardWall_zero hR).not_rows hR (by omega) (by omega) le_rfl (pos_iff_ne_zero.2 h0j))
        ((hardWall_zero hR).not_rows hR (by omega) (by omega) le_rfl (pos_iff_ne_zero.2 h0j'))
  · have h0i' : E' i - α ≠ 0 := fun h =>
      h0i ((hzero_iff hE i hi).2 ((hz i hi).2 ((hzero_iff hE' i hi).1 h)))
    by_cases hle : E i - α ≤ E j - α
    · rw [← hS.row hk (pos_iff_ne_zero.2 h0i) hle bj,
        ← hS.row hk (pos_iff_ne_zero.2 h0i') (hle_iff.1 hle) bj', ei, ej, ei', ej']
      exact hT.row hi hj hk
    · exact iff_of_false (fun h => hle (rows_le hR (by omega) h))
        (fun h => hle (hle_iff.2 (rows_le hR (by omega) h)))

/-- **Lower across `α` (using `ShiftBelow1`):**
Transfers any two-block `Σ₂` (or `Σ₁` when `m2 = 0`) statement on offsets from `γ₁` to `γ₂`
using the corresponding transfer on shifted points from `α + γ₁` to `α + γ₂`. -/
private theorem lower2_pseudo (hR : presents (· ≤ 2) false rows)
    {α a γ γ₁ γ₂ : O} (hS : ShiftBelow1 rows α γ)
    (ha : 0 < a) (haγ : a ≤ γ) (h1γ : γ₁ ≤ γ) (h2 : 0 < γ₂) (h2γ : γ₂ ≤ γ)
    {m1 m2 n : ℕ}
    (hT : ∀ p : Mx, p.inScope (m2 + (m1 + (n + 1))) → ∀ v : ℕ → O,
      (∀ i < n + 1, v i < α + a) →
      sigma rows (· ≤ 2) false (α + γ₁) p [m1, m2] v →
        sigma rows (· ≤ 2) false (α + γ₂) p [m1, m2] v)
    (χ : Mx) (hs : χ.inScope (m2 + (m1 + n))) (u : ℕ → O) (hu : ∀ i < n, u i < a) :
    sigma rows (· ≤ 2) false γ₁ χ [m1, m2] u → sigma rows (· ≤ 2) false γ₂ χ [m1, m2] u := by
  rw [RnFirstPairWitness.sigma_two, RnFirstPairWitness.sigma_two]
  rintro ⟨X, hX, hall⟩
  set N := m2 + (m1 + (n + 1)) with hN_def
  let vα : ℕ → O := fun i => if i < n then α + u i else α
  let D : Set (ℕ → O) :=
    {E | (∀ i < N, E i < α + γ) ∧ ∀ i < n + 1, E (m2 + (m1 + i)) = vα i}
  let Pr : (ℕ → O) → Prop := fun E => (∀ t < m1, α ≤ E (m2 + t)) ∧
    ((∀ t < m2, α ≤ E t) → ev rows χ (fun i => E i - α))
  have hparD : ∀ E ∈ D, ∀ i, m2 + m1 ≤ i → i < m2 + (m1 + n) → α ≤ E i := by
    intro E hE i hi1 hi2
    have e : m2 + (m1 + (i - m2 - m1)) = i := by omega
    have h := hE.2 (i - m2 - m1) (by omega)
    rw [e] at h; rw [h]
    simp only [vα, if_pos (show i - m2 - m1 < n by omega)]
    exact le_self_add
  have hinv : ∀ E ∈ D, ∀ E' ∈ D, SameType rows N E E' → (Pr E ↔ Pr E') := by
    intro E hE E' hE' hT'
    have hz : E (m2 + (m1 + n)) = α := by rw [hE.2 n (by omega)]; simp [vα]
    have hz' : E' (m2 + (m1 + n)) = α := by rw [hE'.2 n (by omega)]; simp [vα]
    have hguard : ∀ i < N, (α ≤ E i ↔ α ≤ E' i) := by
      intro i hi
      have h := (hT' (m2 + (m1 + n)) (by omega) i hi).1
      rwa [hz, hz'] at h
    have heq_α : ∀ i < N, (E i = α ↔ E' i = α) := by
      intro i hi
      have h1 := (hT' i hi (m2 + (m1 + n)) (by omega)).1
      have h2 := (hT' (m2 + (m1 + n)) (by omega) i hi).1
      rw [hz, hz'] at h1 h2
      rw [le_antisymm_iff, le_antisymm_iff, h1, h2]
    have hg1 : (∀ t < m1, α ≤ E (m2 + t)) ↔ (∀ t < m1, α ≤ E' (m2 + t)) :=
      forall_congr' fun t => forall_congr' fun ht => hguard _ (by omega)
    have hg2 : (∀ t < m2, α ≤ E t) ↔ (∀ t < m2, α ≤ E' t) :=
      forall_congr' fun t => forall_congr' fun ht => hguard _ (by omega)
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [← hg1, ← hg2]
    refine and_congr_right fun hxg => imp_congr_right fun hyg => ?_
    have hall_g : ∀ i < m2 + (m1 + n), α ≤ E i := by
      intro i hi
      by_cases h2' : i < m2
      · exact hyg i h2'
      · by_cases h1' : i < m2 + m1
        · have e : m2 + (i - m2) = i := by omega
          have := hxg (i - m2) (by omega); rwa [e] at this
        · exact hparD E hE i (by omega) hi
    have hall_g' : ∀ i < m2 + (m1 + n), α ≤ E' i := fun i hi =>
      (hguard i (by omega)).1 (hall_g i hi)
    apply eval_congr hR χ _ _ _ hs
    exact sameType_unshift1 hR hS (fun i hi => ⟨hall_g i hi, hE.1 i (by omega)⟩)
      (fun i hi => ⟨hall_g' i hi, hE'.1 i (by omega)⟩)
      (fun i hi => heq_α i (by omega)) (hT'.mono (by omega))
  obtain ⟨p, hps, hp⟩ := definable (rows := rows) (show 0 < N by omega) D Pr hinv
  have hvα : ∀ i < n + 1, vα i < α + a := by
    intro i hi
    by_cases hin : i < n
    · simp only [vα, if_pos hin]; exact (add_lt_add_iff_left α).2 (hu i hin)
    · simp only [vα, if_neg hin]; exact lt_add_pos α ha
  have hmem : ∀ (y : Fin m2 → O) (x : Fin m1 → O), (∀ t, y t < α + γ) →
      (∀ t, x t < α + γ) → push m2 y (push m1 x vα) ∈ D := by
    intro y x hy hx
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h2' : i < m2
      · rw [push_lt _ _ h2']; exact hy _
      · rw [push_ge _ _ (by omega)]
        by_cases h1' : i - m2 < m1
        · rw [push_lt _ _ h1']; exact hx _
        · rw [push_ge _ _ (by omega)]
          exact (hvα _ (by omega)).trans_le ((add_le_add_iff_left α).2 haγ)
    · rw [push_ge _ _ (by omega), show m2 + (m1 + i) - m2 = m1 + i by omega,
        push_ge _ _ (by omega), show m1 + i - m1 = i by omega]
  have hsub : ∀ (y : Fin m2 → O) (x : Fin m1 → O) (Y : Fin m2 → O) (X' : Fin m1 → O),
      (∀ t, y t = α + Y t) → (∀ t, x t = α + X' t) → ∀ i < m2 + (m1 + n),
      push m2 y (push m1 x vα) i - α = push m2 Y (push m1 X' u) i := by
    intro y x Y X' hyY hxX i hi
    by_cases h2' : i < m2
    · rw [push_lt y _ h2', push_lt Y _ h2', hyY, Ordinal.add_sub_cancel]
    · have hge : m2 ≤ i := by omega
      rw [push_ge y _ hge, push_ge Y _ hge]
      by_cases h1' : i - m2 < m1
      · rw [push_lt x _ h1', push_lt X' _ h1', hxX, Ordinal.add_sub_cancel]
      · have hge1 : m1 ≤ i - m2 := by omega
        rw [push_ge x _ hge1, push_ge X' _ hge1]
        simp only [vα, if_pos (show i - m2 - m1 < n by omega)]
        exact Ordinal.add_sub_cancel _ _
  have hguard_x : ∀ (y : Fin m2 → O) (x : Fin m1 → O),
      (∀ t < m1, α ≤ push m2 y (push m1 x vα) (m2 + t)) ↔ ∀ t, α ≤ x t := by
    intro y x
    constructor
    · intro h t
      have := h t.val t.isLt
      rwa [push_ge _ _ (by omega), show m2 + t.val - m2 = t.val by omega, push_lt _ _ t.isLt]
        at this
    · intro h t ht
      rw [push_ge _ _ (by omega), show m2 + t - m2 = t by omega, push_lt _ _ ht]
      exact h _
  have hguard_y : ∀ (y : Fin m2 → O) (x : Fin m1 → O),
      (∀ t < m2, α ≤ push m2 y (push m1 x vα) t) ↔ ∀ t, α ≤ y t := by
    intro y x
    constructor
    · intro h t; have := h t.val t.isLt; rwa [push_lt _ _ t.isLt] at this
    · intro h t ht; rw [push_lt _ _ ht]; exact h _
  have hstart : sigma rows (· ≤ 2) false (α + γ₁) p [m1, m2] vα := by
    rw [RnFirstPairWitness.sigma_two]
    refine ⟨fun t => α + X t, fun t => (add_lt_add_iff_left α).2 (hX t), fun y hy => ?_⟩
    refine (hp _ (hmem y _ (fun t => (hy t).trans_le ((add_le_add_iff_left α).2 h1γ))
      (fun t => (add_lt_add_iff_left α).2 ((hX t).trans_le h1γ)))).2 ?_
    refine ⟨(hguard_x y _).2 fun t => le_self_add, fun hyg => ?_⟩
    have hyg' := (hguard_y y _).1 hyg
    refine (eval_congr_eq hR χ hs (hsub y _ (fun t => y t - α) X
      (fun t => (Ordinal.add_sub_cancel_of_le (hyg' t)).symm) (fun t => rfl))).2 ?_
    exact hall _ (fun t => sub_lt_of_lt_add' (hyg' t) (hy t))
  obtain ⟨x', hx', hall'⟩ := (RnFirstPairWitness.sigma_two _ _ _ _ _ _ _ _).1 (hT p hps vα hvα hstart)
  have hD' : ∀ y : Fin m2 → O, (∀ t, y t < α + γ₂) → push m2 y (push m1 x' vα) ∈ D :=
    fun y hy => hmem y x' (fun t => (hy t).trans_le ((add_le_add_iff_left α).2 h2γ))
      (fun t => (hx' t).trans_le ((add_le_add_iff_left α).2 h2γ))
  have hxg : ∀ t, α ≤ x' t := by
    have hy0 : ∀ _t : Fin m2, α < α + γ₂ := fun _ => lt_add_pos α h2
    exact (hguard_x _ x').1 ((hp _ (hD' (fun _ => α) hy0)).1 (hall' _ hy0)).1
  refine ⟨fun t => x' t - α, fun t => sub_lt_of_lt_add' (hxg t) (hx' t), fun Y hY => ?_⟩
  have hyY : ∀ t, α + Y t < α + γ₂ := fun t => (add_lt_add_iff_left α).2 (hY t)
  have hPr := (hp _ (hD' (fun t => α + Y t) hyY)).1 (hall' _ hyY)
  have h := hPr.2 ((hguard_y _ x').2 fun t => le_self_add)
  exact (eval_congr_eq hR χ hs (hsub _ _ Y (fun t => x' t - α) (fun t => rfl)
    (fun t => (Ordinal.add_sub_cancel_of_le (hxg t)).symm))).1 h

/-- **Carlson (2016) §4 Main Structural Lemma (`ρ = 1`):**
If `[0, α] ≰₂ [α + 1, α + γ)`, then `ξ ↦ α + ξ` is an exact `{≤, rows 1, rows 2}`-isomorphism
from `[1, γ]` onto `[α + 1, α + γ]`. -/
theorem mainStructuralLemma (hR : presents (· ≤ 2) false rows) {α : O} :
    ∀ γ : O, NoRow2Across rows α γ →
      ∀ a b : O, 0 < a → a ≤ b → b ≤ γ →
        (rows 1 (α + a) (α + b) ↔ rows 1 a b) ∧ (rows 2 (α + a) (α + b) ↔ rows 2 a b) := by
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro hN2 a b ha hab hbγ
    rcases hbγ.lt_or_eq with hlt | hbe
    · exact ih b hlt (fun u hu y hy hyb => hN2 u hu y hy (hyb.trans ((add_lt_add_iff_left α).2 hlt)))
        a b ha hab le_rfl
    · subst hbe
      have hS : ShiftBelow1 rows α b := fun x y hx hxy hyγ =>
        ih y hyγ (fun u hu z hz hzy => hN2 u hu z hz (hzy.trans ((add_lt_add_iff_left α).2 hyγ)))
          x y hx hxy le_rfl
      suffices key : ∀ k, (k = 1 ∨ k = 2) → (rows k (α + a) (α + b) ↔ rows k a b) from
        ⟨key 1 (Or.inl rfl), key 2 (Or.inr rfl)⟩
      intro k hk
      have hk0 : 0 < k := by omega
      have hk2 : k ≤ 2 := by omega
      rcases hab.lt_or_eq with haγ | rfl
      · have hγ0 : 0 < b := ha.trans haγ
        constructor
        · intro h
          rw [hR.2 k hk0 hk2] at h ⊢
          refine ⟨haγ.le, ?_⟩
          have h2 := two_of_sigEq hk0 h.2
          apply sigEq_of_two hk2
          intro m1 m2 n hm χ hs u hu
          exact ⟨lower2_pseudo hR hS ha haγ.le haγ.le hγ0 le_rfl
              (fun p hps v hv => (h2 m1 m2 (n + 1) hm p hps v hv).1) χ hs u hu,
            lower2_pseudo hR hS ha haγ.le le_rfl ha haγ.le
              (fun p hps v hv => (h2 m1 m2 (n + 1) hm p hps v hv).2) χ hs u hu⟩
        · intro h
          have h1aγ : rows 1 a b := by
            rcases hk with rfl | rfl
            · exact h
            · exact rows2_rows1 hR h
          obtain ⟨m₀, hm₀, hPW1, hPW2⟩ := exists_pseudoWall hR ha (α := α)
          rw [hR.2 k hk0 hk2] at h ⊢
          refine ⟨(add_le_add_iff_left α).2 haγ.le, ?_⟩
          have h2 := two_of_sigEq hk0 h.2
          apply sigEq_of_two hk2
          intro m1 m2 n hm p hs v hv
          exact ⟨lift2_pseudo hR hN2 hS ha haγ h1aγ hm₀ hPW1 hPW2 le_rfl haγ.le haγ.le le_rfl
              (fun χ hχ u hu => (h2 m1 m2 (n + 1) hm χ hχ u hu).1) p hs v hv,
            lift2_pseudo hR hN2 hS ha haγ h1aγ hm₀ hPW1 hPW2 haγ.le le_rfl le_rfl haγ.le
              (fun χ hχ u hu => (h2 m1 m2 (n + 1) hm χ hχ u hu).2) p hs v hv⟩
      · exact iff_of_true (rows_refl hR hk0 hk2 _) (rows_refl hR hk0 hk2 _)

/-- Every `≤₁`-minimal ordinal `κ` satisfies `[0, κ] ≰₂ [κ + 1, ∞)` globally. -/
theorem noRow2Across_of_min1 (hR : presents (· ≤ 2) false rows) {κ : O}
    (hκ : Min1 (rows 1) κ) (γ : O) : NoRow2Across rows κ γ := by
  intro u hu y hκy _ h2
  have h1 : rows 1 u κ := (laws hR).between (rows2_rows1 hR h2) hu hκy.le
  rcases hu.lt_or_eq with hlt | rfl
  · exact hκ u hlt h1
  · exact not_rowTwo_of_min1 hR (by decide) (by decide) hκ hκy h2

/-- **Global Main Structural Lemma for `Min1`:**
For every `κ ∈ Min1 (rows 1)`, `ξ ↦ κ + ξ` is a global `{≤, rows 1, rows 2}`-isomorphism
from `[1, ∞)` onto `[κ + 1, ∞)`. -/
theorem min1_shift_iff (hR : presents (· ≤ 2) false rows) {κ : O} (hκ : Min1 (rows 1) κ)
    {a b : O} (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (κ + a) (κ + b) ↔ rows 1 a b) ∧ (rows 2 (κ + a) (κ + b) ↔ rows 2 a b) :=
  mainStructuralLemma hR b (noRow2Across_of_min1 hR hκ b) a b ha hab le_rfl

end MainStructuralLemma

/-! ### 2. Carlson §5: First Recurrence Theorem for `≤₁` & Additive Indecomposability -/

section FirstRecurrence

variable {rows : Rows}

/-- An ordinal `α` is additively indecomposable (principal for `+`) when `0 < α` and
`∀ γ < α, γ + α = α` (equivalently `∀ γ < α, ∀ δ < α, γ + δ < α`). -/
def AddIndecomp (α : O) : Prop :=
  0 < α ∧ ∀ γ < α, γ + α = α

theorem addIndecomp_add_lt {α γ δ : O} (hα : AddIndecomp α) (hγ : γ < α) (hδ : δ < α) :
    γ + δ < α := by
  calc γ + δ < γ + α := (add_lt_add_iff_left γ).2 hδ
    _ = α := hα.2 γ hγ

theorem addIndecomp_opow_omega (β : O) : AddIndecomp ((ω : O) ^ β) := by
  refine ⟨Ordinal.opow_pos β Ordinal.omega0_pos, fun γ hγ => ?_⟩
  exact Ordinal.add_omega0_opow hγ

theorem addIndecomp_iff_exists_opow {α : O} :
    AddIndecomp α ↔ ∃ β : O, α = (ω : O) ^ β := by
  constructor
  · intro hα
    have hpr : Ordinal.IsPrincipal (· + ·) α := fun a b ha hb => addIndecomp_add_lt hα ha hb
    rcases (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 hpr with rfl | ⟨β, hβ⟩
    · exact absurd hα.1 (lt_irrefl 0)
    · exact ⟨β, hβ.symm⟩
  · rintro ⟨β, rfl⟩
    exact addIndecomp_opow_omega β

theorem isSuccLimit_omega0_opow {β : O} (hβ : 0 < β) : IsSuccLimit ((ω : O) ^ β) := by
  refine ⟨not_isMin_iff.2 ⟨0, Ordinal.opow_pos β Ordinal.omega0_pos⟩, fun γ hγ => ?_⟩
  have h1lt : (1 : O) < (ω : O) ^ β :=
    Ordinal.one_lt_omega0.trans_le (by
      simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.one_le_iff_pos.2 hβ))
  exact hγ.2 (lt_add_one γ) (addIndecomp_add_lt (addIndecomp_opow_omega β) hγ.lt h1lt)

/-- Last Cantor-normal-form term decomposition: every `α > 0` can be written `α = γ + ω^β`,
with `γ < α` when `α` is not additively indecomposable, and `β < η` whenever `α < ω^η`. -/
theorem exists_add_opow_last : ∀ α : O, 0 < α →
    ∃ γ β : O, α = γ + (ω : O) ^ β ∧ (ω : O) ^ β ≤ α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    let β₀ := Ordinal.log ω α
    have hpos : (0 : O) < (ω : O) ^ β₀ := Ordinal.opow_pos β₀ Ordinal.omega0_pos
    have hle : (ω : O) ^ β₀ ≤ α := Ordinal.opow_log_le_self ω hα.ne'
    have hlt1 : α < (ω : O) ^ (β₀ + 1) :=
      Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
    let q := α / (ω : O) ^ β₀
    let r := α % (ω : O) ^ β₀
    have hdiv : (ω : O) ^ β₀ * q + r = α := Ordinal.div_add_mod α ((ω : O) ^ β₀)
    have hr_lt_pow : r < (ω : O) ^ β₀ := Ordinal.mod_lt α hpos.ne'
    have hr_lt : r < α := hr_lt_pow.trans_le hle
    rcases eq_zero_or_pos r with hr0 | hrpos
    · have hq_lt_w : q < ω := by
        rw [Ordinal.opow_add, Ordinal.opow_one] at hlt1
        by_contra hge
        have hle' : (ω : O) ^ β₀ * ω ≤ (ω : O) ^ β₀ * q := mul_le_mul_right (not_lt.1 hge) _
        exact hlt1.not_ge (hle'.trans (le_self_add.trans_eq hdiv))
      obtain ⟨n, hqn⟩ := Ordinal.lt_omega0.1 hq_lt_w
      have hq_pos : 0 < q := by
        by_contra h0
        have hq0 : q = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
        rw [hq0, mul_zero, zero_add, hr0] at hdiv
        exact hα.ne' hdiv.symm
      cases n with
      | zero => rw [hqn, Nat.cast_zero] at hq_pos; exact absurd hq_pos (lt_irrefl 0)
      | succ k =>
        refine ⟨(ω : O) ^ β₀ * (k : O), β₀, ?_, hle⟩
        rw [← hdiv, hr0, add_zero, hqn, Nat.cast_succ, mul_add, mul_one]
    · obtain ⟨γ', β', hr_eq, hβ'_le⟩ := ih r hr_lt hrpos
      refine ⟨(ω : O) ^ β₀ * q + γ', β', ?_, hβ'_le.trans hr_lt.le⟩
      rw [← hdiv, hr_eq, add_assoc]

/-- The `α`-th `≤₁`-component `I_α = [κ_α, lh(κ_α)]` for `α < canonicalAnswer 2`. -/
def CompI (rows : Rows) (α : O) : Set O :=
  Set.Icc (kappaVal rows α) (lhVal α)

/-- **Carlson (2016) Theorem 5.9 (First Recurrence Theorem for `≤₁`):**
For `α, β < canonicalAnswer 2` with `0 < β`, `ξ ↦ lh(κ_α) + ξ` is a `{≤, rows 1, rows 2}`-isomorphism
from `I_β` onto `I_{α + β}`. -/
theorem firstRecurrence_iso (hR : presents (· ≤ 2) false rows) {α β : O}
    (hα : α < canonicalAnswer 2) (hβ : β < canonicalAnswer 2) (hβpos : 0 < β) :
    (∀ x, x ∈ CompI rows β ↔ lhVal α + x ∈ CompI rows (α + β)) ∧
    ∀ x y, x ≤ y →
      (rows 1 (lhVal α + x) (lhVal α + y) ↔ rows 1 x y) ∧
      (rows 2 (lhVal α + x) (lhVal α + y) ↔ rows 2 x y) := by
  have hW : HardWall rows (lhVal α) := canonical_hardWall hR ⟨lhVal α, lhVal_mem hα⟩
  refine ⟨fun x => ?_, fun x y hxy => shift_iff hR hW y x hxy⟩
  simp only [CompI, Set.mem_Icc, kappaVal_add hR hα hβ hβpos, lhVal_add hα hβ,
    add_le_add_iff_left]

/-- **Carlson (2016) Lemma 5.8 (Additive indecomposability of `κ_α`):**
For `0 < α < canonicalAnswer 2`, `κ_α` is additively indecomposable iff `α` is additively
indecomposable. -/
theorem kappaVal_add_indecomp_iff (hR : presents (· ≤ 2) false rows) {α : O}
    (hα0 : 0 < α) (hα : α < canonicalAnswer 2) :
    AddIndecomp (kappaVal rows α) ↔ AddIndecomp α := by
  have hκα0 : 0 < kappaVal rows α := by
    rw [← kappaVal_zero hR]; exact kappaVal_strictMono hR hα0 hα
  constructor
  · intro hκ
    refine ⟨hα0, fun γ hγ => ?_⟩
    by_contra hne
    have hlt : γ + α ≠ α := hne
    -- Write `α = γ + δ` where `δ = α - γ` satisfies `0 < δ < α`
    have hadd : γ + (α - γ) = α := Ordinal.add_sub_cancel_of_le hγ.le
    have hδ0 : 0 < α - γ := by
      by_contra h0
      have h0' : α - γ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      rw [h0', add_zero] at hadd
      exact hγ.ne hadd
    have hδlt : α - γ < α := by
      rcases (Ordinal.sub_le_self α γ).lt_or_eq with hlt' | heq
      · exact hlt'
      · rw [heq] at hadd; exact absurd hadd hne
    have hsum := kappaVal_add hR (hγ.trans hα) (hδlt.trans hα) hδ0
    rw [hadd] at hsum
    have h1 : lhVal γ < kappaVal rows α := lhVal_lt_kappaVal_of_lt hR hγ hα
    have h2 : kappaVal rows (α - γ) < kappaVal rows α := kappaVal_strictMono hR hδlt hα
    exact (addIndecomp_add_lt hκ h1 h2).ne hsum.symm
  · intro hA
    refine ⟨hκα0, fun γ hγ => ?_⟩
    rcases (Order.one_le_iff_pos.2 hα0).eq_or_lt with h1 | h1lt
    · rw [← h1, kappaVal_one hR] at hγ ⊢
      have hγ0 : γ = 0 := Order.lt_one_iff.1 hγ
      rw [hγ0, zero_add]
    · have hlim : IsSuccLimit α := by
        obtain ⟨β, rfl⟩ := addIndecomp_iff_exists_opow.1 hA
        have hβ0 : 0 < β := by
          by_contra h0
          have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
          rw [h0', Ordinal.opow_zero] at h1lt
          exact lt_irrefl 1 h1lt
        exact isSuccLimit_omega0_opow hβ0
      rw [← iSup_lhVal_eq_kappaVal_limit hR hlim hα] at hγ
      obtain ⟨⟨ξ, hξ⟩, hγξ⟩ := Ordinal.lt_iSup_iff.1 hγ
      refine le_antisymm ?_ le_add_self
      calc γ + kappaVal rows α ≤ lhVal ξ + kappaVal rows α :=
            add_le_add hγξ.le le_rfl
        _ = kappaVal rows (ξ + α) := (kappaVal_add hR (hξ.trans hα) hα hα0).symm
        _ = kappaVal rows α := by rw [hA.2 ξ hξ]

end FirstRecurrence

/-! ### 3. Carlson §7: Lemma 7.1, Second Recurrence Theorem for `≤₁`, & Corollaries 7.3–7.4 -/

section SecondRecurrence

variable {rows : Rows}

/-- Every `x < coreBound` lies in a unique `≤₁`-component `[κ_λ, lh(κ_λ)]` with
`λ < canonicalAnswer 2`. -/
theorem exists_kappaIndex_component_of_lt_coreBound (hR : presents (· ≤ 2) false rows)
    {x : O} (hx : x < coreBound) :
    ∃ lam < canonicalAnswer 2, kappaVal rows lam ≤ x ∧ x ≤ lhVal lam := by
  obtain ⟨H, hH, hxH⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound hx
  rw [← canonicalRange_two_eq] at hH
  have hW : HardWall rows H := canonical_hardWall hR ⟨H, hH⟩
  have hbdd : BoundedReach (rows 1) (root (rows 1) x) :=
    boundedReach_of_wall_ge hW ((root_le (laws hR) x).trans hxH)
  obtain ⟨H', hH'⟩ := exists_isLh (laws hR) (closed hR) hbdd
  have hW' : HardWall rows H' := wall_of_isLh (laws hR) (root_min (laws hR) x) hH'
  have hH'le : H' ≤ H :=
    not_lt.1 fun hlt => hW _ ((root_le (laws hR) x).trans hxH) H' hlt hH'.1
  have hH'mem : H' ∈ canonicalRange 2 :=
    (mem_canonicalRange_iff hR).2 ⟨hH'le.trans_lt (canonical_lt_coreBound ⟨H, hH⟩), hW'⟩
  let v : canonicalRange 2 := ⟨H', hH'mem⟩
  refine ⟨valueIndex v, valueIndex_lt_answer v, ?_, ?_⟩
  · rw [kappaVal_eq_root_lhVal rows (valueIndex_lt_answer v), lhVal_valueIndex v,
      root_eq_of_isLh (laws hR) (root_min (laws hR) x) hH']
    exact root_le (laws hR) x
  · rw [lhVal_valueIndex v]
    exact hH'.2 (root_mem (laws hR) x)

/-- **Carlson (2016) Lemma 7.1 (`ρ = 1`):**
If `IsLh (rows 1) α H` with `H - α < coreBound` and `[0, α] ≰₂ [α + 1, H]`,
then `∃ λ < canonicalAnswer 2, H = α + lh(κ_λ)`. -/
theorem lh_eq_add_lhVal_of_noRow2Across (hR : presents (· ≤ 2) false rows)
    {α H : O} (hH : IsLh (rows 1) α H) (hδ_core : H - α < coreBound)
    (hN2 : NoRow2Across rows α (H - α + 1)) :
    ∃ lam < canonicalAnswer 2, H = α + lhVal lam := by
  set δ := H - α with hδ_def
  have hαH : α ≤ H := (laws hR).le hH.1
  have hαδ : α + δ = H := Ordinal.add_sub_cancel_of_le hαH
  rcases eq_zero_or_pos δ with hδ0 | hδpos
  · refine ⟨0, zero_lt_canonicalAnswer_two, ?_⟩
    rw [lhVal_zero, add_zero]
    simpa [hδ0] using hαδ.symm
  · obtain ⟨lam, hlam, hκδ, hδlh⟩ := exists_kappaIndex_component_of_lt_coreBound hR hδ_core
    refine ⟨lam, hlam, ?_⟩
    suffices hδeq : δ = lhVal lam by rw [← hδeq, hαδ]
    by_contra hne
    have hlt : δ < lhVal lam := lt_of_le_of_ne hδlh hne
    have hδ1 : δ + 1 ≤ lhVal lam := Order.add_one_le_of_lt hlt
    have hκpos : 0 < kappaVal rows lam := by
      by_contra h0
      have hκ0 : kappaVal rows lam = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      have hlam0 : lam = 0 := by
        by_contra hne0
        have h1 : kappaVal rows 0 < kappaVal rows lam :=
          kappaVal_strictMono hR (pos_iff_ne_zero.2 hne0) hlam
        rw [kappaVal_zero hR, hκ0] at h1
        exact lt_irrefl 0 h1
      rw [hlam0, lhVal_zero] at hδlh
      exact hδpos.not_ge hδlh
    have hr1 : rows 1 (kappaVal rows lam) (δ + 1) :=
      (laws hR).between (kappaVal_spec hR hlam).2.1.1 (hκδ.trans le_self_add) hδ1
    have hr1_shift : rows 1 (α + kappaVal rows lam) (α + (δ + 1)) :=
      (mainStructuralLemma hR (δ + 1) hN2 (kappaVal rows lam) (δ + 1)
        hκpos (hκδ.trans le_self_add) le_rfl).1.2 hr1
    have hr1_ακ : rows 1 α (α + kappaVal rows lam) :=
      (laws hR).between hH.1 le_self_add (by rw [← hαδ]; exact (add_le_add_iff_left α).2 hκδ)
    have hr1_H1 : rows 1 α (H + 1) := by
      rw [← add_assoc, hαδ] at hr1_shift
      exact (laws hR).trans hr1_ακ hr1_shift
    exact (lt_add_one H).not_ge (hH.2 hr1_H1)

/-- **Step A of Theorem 7.2 (Strict monotonicity of `lh(κ_δ) - κ_δ` at additively indecomposable `δ₂`):**
If `0 < δ₁ < δ₂ < canonicalAnswer 2` and `δ₂` is additively indecomposable, then
`lh(κ_{δ₁}) - κ_{δ₁} < lh(κ_{δ₂}) - κ_{δ₂}`. -/
private theorem lh_sub_kappa_strictMono_of_addIndecomp (hR : presents (· ≤ 2) false rows)
    {δ₁ δ₂ : O} (hδ₁0 : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < canonicalAnswer 2)
    (hInd : AddIndecomp δ₂) :
    lhVal δ₁ - kappaVal rows δ₁ < lhVal δ₂ - kappaVal rows δ₂ := by
  set μ₁ := lhVal δ₁ - kappaVal rows δ₁
  set μ₂ := lhVal δ₂ - kappaVal rows δ₂
  have hδ₁ : δ₁ < canonicalAnswer 2 := hδ₁₂.trans hδ₂
  have hκ₁_add : kappaVal rows δ₁ + μ₁ = lhVal δ₁ :=
    Ordinal.add_sub_cancel_of_le (kappaVal_le_lhVal hR hδ₁)
  have hκ₂_add : kappaVal rows δ₂ + μ₂ = lhVal δ₂ :=
    Ordinal.add_sub_cancel_of_le (kappaVal_le_lhVal hR hδ₂)
  by_contra hle
  have hμ₂₁ : μ₂ ≤ μ₁ := not_lt.1 hle
  -- We prove `rows 1 (κ_{δ₂}) (lh(κ_{δ₂}) + 1)` to contradict `IsLh (rows 1) (κ_{δ₂}) (lh(κ_{δ₂}))`.
  have hlim₂ : IsSuccLimit δ₂ := by
    obtain ⟨β, rfl⟩ := addIndecomp_iff_exists_opow.1 hInd
    have hβ0 : 0 < β := by
      by_contra h0
      have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      rw [h0', Ordinal.opow_zero] at hδ₁₂
      exact (Order.one_le_iff_pos.2 hδ₁0).not_gt hδ₁₂
    exact isSuccLimit_omega0_opow hβ0
  have hreach : rows 1 (kappaVal rows δ₂) (lhVal δ₂ + 1) := by
    rw [hR.2 1 one_pos (by decide)]
    refine ⟨(kappaVal_le_lhVal hR hδ₂).trans le_self_add, ?_⟩
    intro blocks hbl n p hs v hv
    rcases blocks with _ | ⟨m, bs⟩
    · exact Iff.rfl
    · have hbs : bs = [] := by
        cases bs with
        | nil => rfl
        | cons _ _ => simp at hbl
      subst hbs
      constructor
      · rintro ⟨x, hx, hev⟩
        exact ⟨x, fun t => (hx t).trans_le ((kappaVal_le_lhVal hR hδ₂).trans le_self_add), hev⟩
      · rintro ⟨x, hx, hev⟩
        -- Choose `γ < δ₂` so that `lh(κ_γ)` is strictly above all `v i` (`i < n`) and all `x t < κ_{δ₂}`.
        have hsup_lt : ∃ γ < δ₂, (∀ i < n, v i ≤ lhVal γ) ∧
            (∀ t : Fin m, x t < kappaVal rows δ₂ → x t ≤ lhVal γ) := by
          -- Build a finite upper bound below `κ_{δ₂}`
          have hκ₂_pos : 0 < kappaVal rows δ₂ := by
            rw [← kappaVal_zero hR]
            exact kappaVal_strictMono hR (hδ₁0.trans hδ₁₂) hδ₂
          have hfin_v : ∃ Bv < kappaVal rows δ₂, ∀ i < n, v i ≤ Bv := by
            clear hev hx hs
            induction n with
            | zero => exact ⟨0, hκ₂_pos, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
            | succ k ih =>
              obtain ⟨B, hB, hleB⟩ := ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))
              refine ⟨max B (v k), max_lt hB (hv k (Nat.lt_succ_self k)), fun i hi => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
              · exact (hleB i hlt).trans (le_max_left _ _)
              · exact le_max_right _ _
          have hfin_x : ∃ Bx < kappaVal rows δ₂,
              ∀ t : Fin m, x t < kappaVal rows δ₂ → x t ≤ Bx := by
            let f : Fin m → O := fun t => if x t < kappaVal rows δ₂ then x t else 0
            refine ⟨Finset.univ.sup f, ?_, fun t ht => ?_⟩
            · rw [Finset.sup_lt_iff hκ₂_pos]
              intro t _
              dsimp [f]
              split_ifs with h
              · exact h
              · exact hκ₂_pos
            · have hle' : f t ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ t)
              simpa [f, ht] using hle'
          obtain ⟨Bv, hBv, hBv_le⟩ := hfin_v
          obtain ⟨Bx, hBx, hBx_le⟩ := hfin_x
          have hB_lt : max Bv Bx < kappaVal rows δ₂ := max_lt hBv hBx
          rw [← iSup_lhVal_eq_kappaVal_limit hR hlim₂ hδ₂] at hB_lt
          obtain ⟨⟨γ, hγ⟩, hBγ⟩ := Ordinal.lt_iSup_iff.1 hB_lt
          exact ⟨γ, hγ, fun i hi => (hBv_le i hi).trans ((le_max_left Bv Bx).trans hBγ.le),
            fun t ht => (hBx_le t ht).trans ((le_max_right Bv Bx).trans hBγ.le)⟩
        obtain ⟨γ, hγ, hvH, hxH⟩ := hsup_lt
        have hγ_ca : γ < canonicalAnswer 2 := hγ.trans hδ₂
        have hγδ₁ : γ + δ₁ < δ₂ := addIndecomp_add_lt hInd hγ hδ₁₂
        have hγδ₁_ca : γ + δ₁ < canonicalAnswer 2 := hγδ₁.trans hδ₂
        let H := lhVal γ
        have hHW : HardWall rows H := canonical_hardWall hR ⟨H, lhVal_mem hγ_ca⟩
        have hH_lt_κ : H < kappaVal rows (γ + δ₁) := by
          rw [kappaVal_add hR hγ_ca hδ₁ hδ₁0]
          exact lt_add_pos H (by
            rw [← kappaVal_zero hR]; exact kappaVal_strictMono hR hδ₁0 hδ₁)
        have hH_lt_κ₂ : H < kappaVal rows δ₂ := lhVal_lt_kappaVal_of_lt hR hγ hδ₂
        let x' : Fin m → O := fun t =>
          if x t < kappaVal rows δ₂ then x t
          else kappaVal rows (γ + δ₁) + (x t - kappaVal rows δ₂)
        have hx'_lt : ∀ t : Fin m, x' t < kappaVal rows δ₂ := by
          intro t
          dsimp [x']
          split_ifs with ht
          · exact ht
          · have hge : kappaVal rows δ₂ ≤ x t := not_lt.1 ht
            have hle_lh : x t ≤ lhVal δ₂ := by
              have := hx t
              rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at this
              exact this
            have hd_le : x t - kappaVal rows δ₂ ≤ μ₂ := by
              apply (add_le_add_iff_left (kappaVal rows δ₂)).1
              rw [Ordinal.add_sub_cancel_of_le hge, hκ₂_add]
              exact hle_lh
            have hle_lh1 : kappaVal rows (γ + δ₁) + (x t - kappaVal rows δ₂) ≤ lhVal (γ + δ₁) := by
              rw [kappaVal_add hR hγ_ca hδ₁ hδ₁0, lhVal_add hγ_ca hδ₁, add_assoc]
              exact (add_le_add_iff_left H).2
                (((add_le_add_iff_left (kappaVal rows δ₁)).2 (hd_le.trans hμ₂₁)).trans_eq hκ₁_add)
            exact hle_lh1.trans_lt (lhVal_lt_kappaVal_of_lt hR hγδ₁ hδ₂)
        refine ⟨x', hx'_lt, ?_⟩
        -- Show `SameType` between `push m x v` and `push m x' v` on `m + n` slots!
        have hST : SameType rows (m + n) (push m x v) (push m x' v) := by
          have hslot : ∀ i < m + n,
              (push m x v i ≤ H ∧ push m x' v i = push m x v i) ∨
              (kappaVal rows δ₂ ≤ push m x v i ∧
               push m x v i ≤ lhVal δ₂ ∧
               push m x' v i = kappaVal rows (γ + δ₁) + (push m x v i - kappaVal rows δ₂)) := by
            intro i hi
            by_cases hm : i < m
            · rw [push_lt x v hm, push_lt x' v hm]
              by_cases hlt : x ⟨i, hm⟩ < kappaVal rows δ₂
              · exact Or.inl ⟨hxH ⟨i, hm⟩ hlt, by simp [x', hlt]⟩
              · have hge : kappaVal rows δ₂ ≤ x ⟨i, hm⟩ := not_lt.1 hlt
                have hle_lh : x ⟨i, hm⟩ ≤ lhVal δ₂ := by
                  have := hx ⟨i, hm⟩
                  rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at this
                  exact this
                exact Or.inr ⟨hge, hle_lh, by simp [x', hlt]⟩
            · have hge : m ≤ i := by omega
              rw [push_ge x v hge, push_ge x' v hge]
              exact Or.inl ⟨hvH (i - m) (by omega), rfl⟩
          apply sameType_of_rows
          intro i hi j hj
          rcases hslot i hi with ⟨hiH, hiEq⟩ | ⟨hi_ge, hi_le, hiEq⟩ <;>
            rcases hslot j hj with ⟨hjH, hjEq⟩ | ⟨hj_ge, hj_le, hjEq⟩
          · rw [hiEq, hjEq]; exact ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
          · have hlt1 : H < push m x v j := hH_lt_κ₂.trans_le hj_ge
            have hlt2 : H < push m x' v j := by
              rw [hjEq]; exact hH_lt_κ.trans_le le_self_add
            rw [hiEq]
            refine ⟨iff_of_true (hiH.trans hlt1.le) (hiH.trans hlt2.le), fun k hk => ?_⟩
            exact iff_of_false
              (hHW.not_rows hR (by omega) (by omega) hiH hlt1)
              (hHW.not_rows hR (by omega) (by omega) hiH hlt2)
          · have hlt1 : push m x v j < push m x v i := hjH.trans_lt (hH_lt_κ₂.trans_le hi_ge)
            have hlt2 : push m x' v j < push m x' v i := by
              rw [hiEq, hjEq]; exact hjH.trans_lt (hH_lt_κ.trans_le le_self_add)
            refine ⟨iff_of_false (not_le.2 hlt1) (not_le.2 hlt2), fun k hk => ?_⟩
            exact iff_of_false
              (fun h => not_le.2 hlt1 (rows_le hR (by omega) h))
              (fun h => not_le.2 hlt2 (rows_le hR (by omega) h))
          · set di := push m x v i - kappaVal rows δ₂
            set dj := push m x v j - kappaVal rows δ₂
            have hei : kappaVal rows δ₂ + di = push m x v i :=
              Ordinal.add_sub_cancel_of_le hi_ge
            have hej : kappaVal rows δ₂ + dj = push m x v j :=
              Ordinal.add_sub_cancel_of_le hj_ge
            have hdj_le : dj ≤ μ₂ := by
              apply (add_le_add_iff_left (kappaVal rows δ₂)).1
              rw [hej, hκ₂_add]; exact hj_le
            have hle_iff : push m x v i ≤ push m x v j ↔ push m x' v i ≤ push m x' v j := by
              rw [← hei, ← hej, hiEq, hjEq, add_le_add_iff_left, add_le_add_iff_left]
            refine ⟨hle_iff, fun k hk => ?_⟩
            rw [← hei, ← hej, hiEq, hjEq]
            by_cases hdi0 : di = 0
            · rw [hdi0, add_zero, add_zero]
              rcases eq_zero_or_pos dj with hdj0 | hdjpos
              · rw [hdj0, add_zero, add_zero]
                exact iff_of_true (rows_refl hR (by omega) (by omega) _)
                  (rows_refl hR (by omega) (by omega) _)
              · rcases hk with rfl | rfl
                · have hr1_a : rows 1 (kappaVal rows δ₂) (kappaVal rows δ₂ + dj) :=
                    (laws hR).between (kappaVal_spec hR hδ₂).2.1.1 le_self_add
                      (by rw [← hκ₂_add]; exact (add_le_add_iff_left _).2 hdj_le)
                  have hr1_b : rows 1 (kappaVal rows (γ + δ₁)) (kappaVal rows (γ + δ₁) + dj) := by
                    have hle_lh1 : kappaVal rows (γ + δ₁) + dj ≤ lhVal (γ + δ₁) := by
                      rw [kappaVal_add hR hγ_ca hδ₁ hδ₁0, lhVal_add hγ_ca hδ₁, add_assoc]
                      exact (add_le_add_iff_left H).2
                        (((add_le_add_iff_left (kappaVal rows δ₁)).2 (hdj_le.trans hμ₂₁)).trans_eq hκ₁_add)
                    exact (laws hR).between (kappaVal_spec hR hγδ₁_ca).2.1.1 le_self_add hle_lh1
                  exact iff_of_true hr1_a hr1_b
                · exact iff_of_false
                    (not_rowTwo_of_min1 hR (by decide) (by decide) (kappaVal_spec hR hδ₂).1
                      (lt_add_pos _ hdjpos))
                    (not_rowTwo_of_min1 hR (by decide) (by decide) (kappaVal_spec hR hγδ₁_ca).1
                      (lt_add_pos _ hdjpos))
            · have hdi_pos : 0 < di := pos_iff_ne_zero.2 hdi0
              by_cases hdij : di ≤ dj
              · rcases hk with rfl | rfl
                · rw [(min1_shift_iff hR (kappaVal_spec hR hδ₂).1 hdi_pos hdij).1,
                    (min1_shift_iff hR (kappaVal_spec hR hγδ₁_ca).1 hdi_pos hdij).1]
                · rw [(min1_shift_iff hR (kappaVal_spec hR hδ₂).1 hdi_pos hdij).2,
                    (min1_shift_iff hR (kappaVal_spec hR hγδ₁_ca).1 hdi_pos hdij).2]
              · exact iff_of_false
                  (fun h => hdij ((add_le_add_iff_left _).1 (rows_le hR (by omega) h)))
                  (fun h => hdij ((add_le_add_iff_left _).1 (rows_le hR (by omega) h)))
        exact mt (eval_congr hR p (m + n) _ _ (by simpa using hs) hST).2 hev
  exact (lt_add_one (lhVal δ₂)).not_ge ((kappaVal_spec hR hδ₂).2.1.2 hreach)

/-- Monotonicity of `Matrix.inScope` in the variable bound. -/
private theorem inScope_mono : ∀ (p : Mx) {m n : ℕ}, p.inScope m → m ≤ n → p.inScope n
  | .eqn _ _, _, _, ⟨h1, h2⟩, hmn => ⟨h1.trans_le hmn, h2.trans_le hmn⟩
  | .le _ _, _, _, ⟨h1, h2⟩, hmn => ⟨h1.trans_le hmn, h2.trans_le hmn⟩
  | .row _ _ _, _, _, ⟨h1, h2⟩, hmn => ⟨h1.trans_le hmn, h2.trans_le hmn⟩
  | .add _ _ _, _, _, ⟨h1, h2, h3⟩, hmn => ⟨h1.trans_le hmn, h2.trans_le hmn, h3.trans_le hmn⟩
  | .neg p, _, _, h, hmn => inScope_mono p h hmn
  | .conj p q, _, _, ⟨h1, h2⟩, hmn => ⟨inScope_mono p h1 hmn, inScope_mono q h2 hmn⟩

/-- For any `β < canonicalAnswer 2`, `lhVal β` is `valueIs rows 2 c (lhVal β)` for some valid
order-2 pattern code `c`. -/
private theorem exists_code_valueIs_lhVal (hR : presents (· ≤ 2) false rows)
    {β : O} (hβ : β < canonicalAnswer 2) :
    ∃ c : ℕ, pattern 2 c ∧ valueIs rows 2 c (lhVal β) := by
  rcases lhVal_mem hβ with ⟨c, hc, heq⟩
  refine ⟨c, hc, ?_⟩
  rw [← heq, ← RnCodedMinima.codeValue_eq_canonical hR hc]
  exact RnCodedMinima.codeValue_valueIs hR hc

/-- Helper: given a `≤₁`-minimal ordinal `κ` with `rows 1 κ (κ + lhVal β + 1)` (`β < canonicalAnswer 2`)
and a valid code `c` with `valueIs rows 2 c (lhVal β)`, `Σ₁`-reflection produces a `≤₁`-minimal
`κ_{α'} < κ` (`0 < α' < canonicalAnswer 2`) whose component `[κ_{α'}, lhVal α']` satisfies
`lhVal β ≤ lhVal α' - κ_{α'}`. -/
private theorem exists_smaller_component_ge_lhVal (hR : presents (· ≤ 2) false rows)
    {κ β : O} (hκ : Min1 (rows 1) κ) (hκ_pos : 0 < κ) (hκ_le : κ ≤ coreBound)
    (hβ : β < canonicalAnswer 2)
    (hreach : rows 1 κ (κ + lhVal β + 1)) :
    ∃ α' < canonicalAnswer 2, 0 < α' ∧ kappaVal rows α' < κ ∧
      lhVal β ≤ lhVal α' - kappaVal rows α' := by
  obtain ⟨c, hc, hval⟩ := exists_code_valueIs_lhVal hR hβ
  obtain ⟨f, hfc, hftop⟩ := hval.1
  let m := size c
  have hm : 0 < m := hc.1
  let N := m + 1
  -- Build tuple `y : Fin N → O` with `y 0 = κ` and `y (i + 1) = κ + f i`.
  let y : Fin N → O := fun t => if h : t.val = 0 then κ else κ + f ⟨t.val - 1, by omega⟩
  have hy_lt : ∀ t : Fin N, y t < κ + lhVal β + 1 := by
    intro t
    dsimp [y]
    split_ifs with h0
    · exact le_self_add.trans_lt (lt_add_one _)
    · have hle : f ⟨t.val - 1, by omega⟩ ≤ lhVal β := hftop.2 ⟨_, rfl⟩
      exact ((add_le_add_iff_left κ).2 hle).trans_lt (lt_add_one _)
  -- Matrix saying `x` has the same atomic diagram as `y` and `v 0 < x t` for all `t` (with `v 0 = 0`).
  let u0 : ℕ → O := push N y (fun _ => 0)
  let p_pos : Mx := RnSerialCalibration.conjL ((List.finRange N).map fun t => .neg (.le t.val N))
  let p : Mx := .conj (diag (tbl rows N u0)) p_pos
  have hp_scope : p.inScope (N + 1) := by
    refine ⟨?_, ?_⟩
    · exact inScope_mono _ (RnSerialCalibration.diag_scope (by omega) _) (by omega)
    · apply RnSerialCalibration.conjL_scope (by omega)
      intro q hq
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hq
      exact ⟨by omega, by omega⟩
  have hsig : sigma rows (· ≤ 2) false (κ + lhVal β + 1) (.neg p) [N] (fun _ => 0) := by
    refine ⟨y, hy_lt, ?_⟩
    change ¬ ¬ (ev rows (diag (tbl rows N u0)) (push N y (fun _ => 0)) ∧
      ev rows p_pos (push N y (fun _ => 0)))
    rw [not_not]
    refine ⟨(ev_diag _ _).2 rfl, ?_⟩
    rw [RnSerialCalibration.ev_conjL]
    intro q hq
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hq
    change ¬ (push N y (fun _ => 0) t.val ≤ push N y (fun _ => 0) N)
    rw [push_lt y _ t.isLt, push_ge y _ le_rfl]
    refine not_le.2 ?_
    dsimp [y]
    split_ifs
    · exact hκ_pos
    · exact hκ_pos.trans_le le_self_add
  have hsig' := (((hR.2 1 one_pos (by decide) κ (κ + lhVal β + 1)).1 hreach).2
    [N] le_rfl 1 (.neg p) (by simpa [OriginalProblems.Patterns.Matrix.inScope] using hp_scope)
    (fun _ => 0) (fun i hi => hκ_pos)).2 hsig
  obtain ⟨x', hx', hev'⟩ := hsig'
  have hev_p : ev rows (diag (tbl rows N u0)) (push N x' (fun _ => 0)) ∧
      ev rows p_pos (push N x' (fun _ => 0)) := by
    change ¬ ¬ _ at hev'
    exact not_not.1 hev'
  have hST : SameType rows N (push N y (fun _ => 0)) (push N x' (fun _ => 0)) := by
    have heq := (ev_diag (rows := rows) (tbl rows N u0) (push N x' (fun _ => 0))).1 hev_p.1
    exact RnSerialCalibration.sameType_of_tbl heq.symm
  have hx'_pos : ∀ t : Fin N, 0 < x' t := by
    intro t
    have hq := (RnSerialCalibration.ev_conjL (rows := rows) _ _).1 hev_p.2
      (.neg (.le t.val N)) (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
    change ¬ (push N x' (fun _ => 0) t.val ≤ push N x' (fun _ => 0) N) at hq
    rw [push_lt x' _ t.isLt, push_ge x' _ le_rfl] at hq
    exact lt_of_not_ge hq
  -- Locate `x' 0` in a `≤₁`-component `[κ_{α'}, lhVal α']` with `0 < α' < canonicalAnswer 2`.
  have hx0_core : x' ⟨0, by omega⟩ < coreBound := (hx' ⟨0, by omega⟩).trans_le hκ_le
  obtain ⟨α', hα', hκα'_le, hle_lhα'⟩ := exists_kappaIndex_component_of_lt_coreBound hR hx0_core
  have hα'_pos : 0 < α' := by
    by_contra h0
    have hα0 : α' = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    rw [hα0, lhVal_zero] at hle_lhα'
    exact (hx'_pos ⟨0, by omega⟩).not_ge hle_lhα'
  have hκα'_lt : kappaVal rows α' < κ := hκα'_le.trans_lt (hx' ⟨0, by omega⟩)
  -- Every `x' t` lies in `[κ_{α'}, lhVal α']`.
  have hx'_in : ∀ t : Fin N, kappaVal rows α' ≤ x' t ∧ x' t ≤ lhVal α' := by
    intro t
    have hy0_le : y ⟨0, by omega⟩ ≤ y t := by
      dsimp [y]; split_ifs <;> simp
    have hy0_r1 : rows 1 (y ⟨0, by omega⟩) (y t) := by
      have hκ_eq : y ⟨0, by omega⟩ = κ := by simp [y]
      rw [hκ_eq]
      exact (laws hR).between hreach (hκ_eq ▸ hy0_le) (hy_lt t).le
    have hx0_r1 : rows 1 (x' ⟨0, by omega⟩) (x' t) := by
      have h := (hST 0 (by omega) t.val t.isLt).2.1
      rw [push_lt y _ (by omega), push_lt y _ t.isLt,
        push_lt x' _ (by omega), push_lt x' _ t.isLt] at h
      exact h.1 hy0_r1
    have hr1_root : rows 1 (kappaVal rows α') (x' ⟨0, by omega⟩) :=
      (laws hR).between (kappaVal_spec hR hα').2.1.1 hκα'_le hle_lhα'
    have hr1_t : rows 1 (kappaVal rows α') (x' t) := (laws hR).trans hr1_root hx0_r1
    exact ⟨(laws hR).le hr1_t, (kappaVal_spec hR hα').2.1.2 hr1_t⟩
  -- Define `g : Fin m → O` by `g i = x' (i + 1) - κ_{α'}` and show `covers rows 2 c g`.
  let g : Fin m → O := fun i => x' ⟨i.val + 1, by omega⟩ - kappaVal rows α'
  have hg_add : ∀ i : Fin m, kappaVal rows α' + g i = x' ⟨i.val + 1, by omega⟩ :=
    fun i => Ordinal.add_sub_cancel_of_le (hx'_in ⟨i.val + 1, by omega⟩).1
  have hgc : covers rows 2 c g := by
    refine ⟨fun a b hab => ?_, fun k hk a b hr => ?_⟩
    · apply (add_lt_add_iff_left (kappaVal rows α')).1
      rw [hg_add a, hg_add b]
      have h := (hST (b.val + 1) (by omega) (a.val + 1) (by omega)).1
      rw [push_lt y _ (by omega), push_lt y _ (by omega),
        push_lt x' _ (by omega), push_lt x' _ (by omega)] at h
      refine lt_of_not_ge fun hle => ?_
      have hyle : y ⟨b.val + 1, by omega⟩ ≤ y ⟨a.val + 1, by omega⟩ := h.2 hle
      have hfb : κ + f b ≤ κ + f a := by simpa [y] using hyle
      exact (hfc.1 hab).not_ge ((add_le_add_iff_left κ).1 hfb)
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · rw [hR.1]
        have hle_ab : a ≤ b := by
          have := hfc.2 0 (by decide) a b hr
          rw [hR.1] at this
          exact hfc.1.le_iff_le.1 this
        rcases hle_ab.lt_or_eq with hlt | rfl
        · exact (by
            apply (add_lt_add_iff_left (kappaVal rows α')).1
            rw [hg_add a, hg_add b]
            have h := (hST (b.val + 1) (by omega) (a.val + 1) (by omega)).1
            rw [push_lt y _ (by omega), push_lt y _ (by omega),
              push_lt x' _ (by omega), push_lt x' _ (by omega)] at h
            refine lt_of_not_ge fun hle => ?_
            have hfb : κ + f b ≤ κ + f a := by simpa [y] using h.2 hle
            exact (hfc.1 hlt).not_ge ((add_le_add_iff_left κ).1 hfb) : g a < g b).le
        · exact le_rfl
      · have hrf : rows 1 (f a) (f b) := hfc.2 1 (by decide) a b hr
        rcases (rows_le hR (by decide) hrf).lt_or_eq with hfab | hfeq
        · rcases eq_zero_or_pos (f a) with hfa0 | hfa_pos
          · rw [hfa0] at hrf hfab
            exact absurd hrf ((hardWall_zero hR).not_rows hR one_pos (by decide) le_rfl hfab)
          · have hga_pos : 0 < g a := by
              apply (add_lt_add_iff_left (kappaVal rows α')).1
              rw [add_zero, hg_add a]
              have hlt_y : y ⟨0, by omega⟩ < y ⟨a.val + 1, by omega⟩ := by
                simpa [y] using lt_add_pos κ hfa_pos
              have h := (hST (a.val + 1) (by omega) 0 (by omega)).1
              rw [push_lt y _ (by omega), push_lt y _ (by omega),
                push_lt x' _ (by omega), push_lt x' _ (by omega)] at h
              exact hκα'_le.trans_lt (lt_of_not_ge fun hle => hlt_y.not_ge (h.2 hle))
            have hgab : g a ≤ g b := by
              apply (add_le_add_iff_left (kappaVal rows α')).1
              rw [hg_add a, hg_add b]
              have h := (hST (a.val + 1) (by omega) (b.val + 1) (by omega)).1
              rw [push_lt y _ (by omega), push_lt y _ (by omega),
                push_lt x' _ (by omega), push_lt x' _ (by omega)] at h
              exact h.1 (by simpa [y] using (add_le_add_iff_left κ).2 hfab.le)
            have hry : rows 1 (y ⟨a.val + 1, by omega⟩) (y ⟨b.val + 1, by omega⟩) := by
              simpa [y] using (min1_shift_iff hR hκ hfa_pos hfab.le).1.2 hrf
            have hrx : rows 1 (x' ⟨a.val + 1, by omega⟩) (x' ⟨b.val + 1, by omega⟩) := by
              have h := (hST (a.val + 1) (by omega) (b.val + 1) (by omega)).2.1
              rw [push_lt y _ (by omega), push_lt y _ (by omega),
                push_lt x' _ (by omega), push_lt x' _ (by omega)] at h
              exact h.1 hry
            rw [← hg_add a, ← hg_add b] at hrx
            exact (min1_shift_iff hR (kappaVal_spec hR hα').1 hga_pos hgab).1.1 hrx
        · have hab_eq : a = b := hfc.1.injective hfeq
          subst hab_eq
          exact rows_refl hR one_pos (by decide) _
      · have hrf : rows 2 (f a) (f b) := hfc.2 2 (by decide) a b hr
        rcases (rows_le hR (by decide) hrf).lt_or_eq with hfab | hfeq
        · rcases eq_zero_or_pos (f a) with hfa0 | hfa_pos
          · rw [hfa0] at hrf hfab
            exact absurd hrf ((hardWall_zero hR).not_rows hR (by decide) (by decide) le_rfl hfab)
          · have hga_pos : 0 < g a := by
              apply (add_lt_add_iff_left (kappaVal rows α')).1
              rw [add_zero, hg_add a]
              have hlt_y : y ⟨0, by omega⟩ < y ⟨a.val + 1, by omega⟩ := by
                simpa [y] using lt_add_pos κ hfa_pos
              have h := (hST (a.val + 1) (by omega) 0 (by omega)).1
              rw [push_lt y _ (by omega), push_lt y _ (by omega),
                push_lt x' _ (by omega), push_lt x' _ (by omega)] at h
              exact hκα'_le.trans_lt (lt_of_not_ge fun hle => hlt_y.not_ge (h.2 hle))
            have hgab : g a ≤ g b := by
              apply (add_le_add_iff_left (kappaVal rows α')).1
              rw [hg_add a, hg_add b]
              have h := (hST (a.val + 1) (by omega) (b.val + 1) (by omega)).1
              rw [push_lt y _ (by omega), push_lt y _ (by omega),
                push_lt x' _ (by omega), push_lt x' _ (by omega)] at h
              exact h.1 (by simpa [y] using (add_le_add_iff_left κ).2 hfab.le)
            have hry : rows 2 (y ⟨a.val + 1, by omega⟩) (y ⟨b.val + 1, by omega⟩) := by
              simpa [y] using (min1_shift_iff hR hκ hfa_pos hfab.le).2.2 hrf
            have hrx : rows 2 (x' ⟨a.val + 1, by omega⟩) (x' ⟨b.val + 1, by omega⟩) := by
              have h := (hST (a.val + 1) (by omega) (b.val + 1) (by omega)).2.2
              rw [push_lt y _ (by omega), push_lt y _ (by omega),
                push_lt x' _ (by omega), push_lt x' _ (by omega)] at h
              exact h.1 hry
            rw [← hg_add a, ← hg_add b] at hrx
            exact (min1_shift_iff hR (kappaVal_spec hR hα').1 hga_pos hgab).2.1 hrx
        · have hab_eq : a = b := hfc.1.injective hfeq
          subst hab_eq
          exact rows_refl hR (by decide) (by decide) _
  have hle_top : lhVal β ≤ g ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
    apply hval.2
    refine ⟨g, hgc, ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hgc.1.monotone (Fin.le_def.2 (by dsimp; omega))
  have hg_top_le : g ⟨m - 1, Nat.sub_lt hm one_pos⟩ ≤ lhVal α' - kappaVal rows α' := by
    apply (add_le_add_iff_left (kappaVal rows α')).1
    rw [hg_add ⟨m - 1, Nat.sub_lt hm one_pos⟩,
      Ordinal.add_sub_cancel_of_le (kappaVal_le_lhVal hR hα')]
    exact (hx'_in ⟨m - 1 + 1, by omega⟩).2
  exact ⟨α', hα', hα'_pos, hκα'_lt, hle_top.trans hg_top_le⟩

/-- **Carlson (2016) Theorem 7.2 (Second Recurrence Theorem for `≤₁`, `ρ = 1`):**
For every ordinal `β` with `ω^β < canonicalAnswer 2`,
`lh(κ_{ω^β}) = κ_{ω^β} + lh(κ_β)`. -/
theorem secondRecurrence_lhVal (hR : presents (· ≤ 2) false rows) :
    ∀ β : O, (ω : O) ^ β < canonicalAnswer 2 →
      lhVal ((ω : O) ^ β) = kappaVal rows ((ω : O) ^ β) + lhVal β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hα
    set α := (ω : O) ^ β
    have hα_pos : 0 < α := Ordinal.opow_pos β Ordinal.omega0_pos
    have hα_ind : AddIndecomp α := addIndecomp_opow_omega β
    have hβ_le_α : β ≤ α := Ordinal.right_le_opow β Ordinal.one_lt_omega0
    have hβ_ca : β < canonicalAnswer 2 := hβ_le_α.trans_lt hα
    -- By Lemma 7.1, `lhVal α = κ_α + lhVal lam` for some `lam < canonicalAnswer 2`.
    have hδ_core : lhVal α - kappaVal rows α < coreBound :=
      (Ordinal.sub_le_self _ _).trans_lt (lhVal_lt_coreBound hα)
    obtain ⟨lam, hlam, hlh_eq⟩ := lh_eq_add_lhVal_of_noRow2Across hR
      (kappaVal_spec hR hα).2.1 hδ_core
      (noRow2Across_of_min1 hR (kappaVal_spec hR hα).1 _)
    suffices hlam_eq : lam = β by rwa [← hlam_eq]
    -- Lower bound: `β ≤ lam` via Step A (`lh_sub_kappa_strictMono_of_addIndecomp`).
    have hβ_le_lam : β ≤ lam := by
      refine le_of_forall_lt fun β' hβ' => ?_
      have hα'_lt : (ω : O) ^ β' < α :=
        (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ'
      have hα'_pos : 0 < (ω : O) ^ β' := Ordinal.opow_pos β' Ordinal.omega0_pos
      have hih := ih β' hβ' (hα'_lt.trans hα)
      have hstrict := lh_sub_kappa_strictMono_of_addIndecomp hR hα'_pos hα'_lt hα hα_ind
      rw [hih, Ordinal.add_sub_cancel, hlh_eq, Ordinal.add_sub_cancel] at hstrict
      by_contra hge
      exact hstrict.not_ge (by
        rcases (not_lt.1 hge).lt_or_eq with hlt' | rfl
        · exact (lhVal_strictMono hlt' (hβ'.trans hβ_ca)).le
        · exact le_rfl)
    -- Upper bound: `lam ≤ β` via `exists_smaller_component_ge_lhVal` + IH.
    refine le_antisymm ?_ hβ_le_lam
    by_contra hlt
    have hβ_lt_lam : β < lam := not_le.1 hlt
    have hlh_lt : lhVal β < lhVal lam := lhVal_strictMono hβ_lt_lam hlam
    have hreach : rows 1 (kappaVal rows α) (kappaVal rows α + lhVal β + 1) := by
      have hle : kappaVal rows α + lhVal β + 1 ≤ lhVal α := by
        rw [hlh_eq, add_assoc]
        exact (add_le_add_iff_left _).2 (Order.add_one_le_of_lt hlh_lt)
      exact (laws hR).between (kappaVal_spec hR hα).2.1.1 (le_self_add.trans le_self_add) hle
    have hκα_pos : 0 < kappaVal rows α := by
      rw [← kappaVal_zero hR]; exact kappaVal_strictMono hR hα_pos hα
    obtain ⟨α', hα', hα'_pos, hκα'_lt, hβ_le_sub⟩ :=
      exists_smaller_component_ge_lhVal hR (kappaVal_spec hR hα).1 hκα_pos
        (kappaVal_lt_coreBound hR hα).le hβ_ca hreach
    have hα'_lt_α : α' < α := by
      by_contra hge
      rcases (not_lt.1 hge).lt_or_eq with hlt' | rfl
      · exact hκα'_lt.not_ge (kappaVal_strictMono hR hlt' hα').le
      · exact hκα'_lt.false
    obtain ⟨γ', β', hα'_eq, hpow_le⟩ := exists_add_opow_last α' hα'_pos
    have hβ'_lt_β : β' < β := by
      have hpow_lt : (ω : O) ^ β' < (ω : O) ^ β := hpow_le.trans_lt hα'_lt_α
      exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 hpow_lt
    have hpow_ca : (ω : O) ^ β' < canonicalAnswer 2 := (hpow_le.trans_lt hα'_lt_α).trans hα
    have hγ'_ca : γ' < canonicalAnswer 2 := (le_self_add.trans_eq hα'_eq.symm).trans_lt hα'
    have hlh_α' : lhVal α' = kappaVal rows α' + lhVal β' := by
      rw [hα'_eq, lhVal_add hγ'_ca hpow_ca,
        kappaVal_add hR hγ'_ca hpow_ca (Ordinal.opow_pos β' Ordinal.omega0_pos),
        ih β' hβ'_lt_β hpow_ca, add_assoc]
    rw [hlh_α', Ordinal.add_sub_cancel] at hβ_le_sub
    exact (lhVal_strictMono hβ'_lt_β hβ_ca).not_ge hβ_le_sub

/-- **Carlson (2016) Theorem 7.2 (Interval Isomorphism form):**
For every `β` with `ω^β < canonicalAnswer 2`, `ξ ↦ κ_{ω^β} + ξ` is an exact
`{≤, rows 1, rows 2}`-isomorphism from `(0, lh(κ_β)]` onto `(κ_{ω^β}, lh(κ_{ω^β})]`. -/
theorem secondRecurrence_iso (hR : presents (· ≤ 2) false rows) {β : O}
    (hα : (ω : O) ^ β < canonicalAnswer 2) :
    (∀ x, 0 < x → (x ≤ lhVal β ↔ kappaVal rows ((ω : O) ^ β) + x ≤ lhVal ((ω : O) ^ β))) ∧
    ∀ a b, 0 < a → a ≤ b →
      (rows 1 (kappaVal rows ((ω : O) ^ β) + a) (kappaVal rows ((ω : O) ^ β) + b) ↔ rows 1 a b) ∧
      (rows 2 (kappaVal rows ((ω : O) ^ β) + a) (kappaVal rows ((ω : O) ^ β) + b) ↔ rows 2 a b) := by
  refine ⟨fun x _ => ?_, fun a b ha hab =>
    min1_shift_iff hR (kappaVal_spec hR hα).1 ha hab⟩
  rw [secondRecurrence_lhVal hR β hα, add_le_add_iff_left]

/-- **Carlson (2016) Corollary 7.3 (`ρ = 1`):**
For all `γ, β` with `γ + ω^β < canonicalAnswer 2`,
`lh(κ_{γ + ω^β}) = κ_{γ + ω^β} + lh(κ_β)`. -/
theorem lhVal_add_opow (hR : presents (· ≤ 2) false rows) {γ β : O}
    (h : γ + (ω : O) ^ β < canonicalAnswer 2) :
    lhVal (γ + (ω : O) ^ β) = kappaVal rows (γ + (ω : O) ^ β) + lhVal β := by
  have hγ : γ < canonicalAnswer 2 := le_self_add.trans_lt h
  have hpow : (ω : O) ^ β < canonicalAnswer 2 := le_add_self.trans_lt h
  rw [lhVal_add hγ hpow,
    kappaVal_add hR hγ hpow (Ordinal.opow_pos β Ordinal.omega0_pos),
    secondRecurrence_lhVal hR β hpow, add_assoc]

/-- **Carlson (2016) Corollary 7.4 (Part 1 — Epsilon characterization):**
For `0 < α < canonicalAnswer 2`, `κ_α ≤₁ κ_α + κ_α ↔ ω^α = α`. -/
theorem kappaVal_rowOne_double_iff_epsilon (hR : presents (· ≤ 2) false rows) {α : O}
    (hα0 : 0 < α) (hα : α < canonicalAnswer 2) :
    rows 1 (kappaVal rows α) (kappaVal rows α + kappaVal rows α) ↔ (ω : O) ^ α = α := by
  constructor
  · intro hdouble
    obtain ⟨γ, β, hα_eq, _⟩ := exists_add_opow_last α hα0
    have hlh : lhVal α = kappaVal rows α + lhVal β := by
      rw [hα_eq]; exact lhVal_add_opow hR (hα_eq ▸ hα)
    have hle : kappaVal rows α + kappaVal rows α ≤ kappaVal rows α + lhVal β := by
      rw [← hlh]; exact (kappaVal_spec hR hα).2.1.2 hdouble
    have hκ_le : kappaVal rows α ≤ lhVal β := (add_le_add_iff_left _).1 hle
    have hα_le_β : α ≤ β := by
      by_contra hlt
      exact (lhVal_lt_kappaVal_of_lt hR (not_le.1 hlt) hα).not_ge hκ_le
    refine le_antisymm ?_ (Ordinal.right_le_opow α Ordinal.one_lt_omega0)
    calc (ω : O) ^ α ≤ (ω : O) ^ β := Ordinal.opow_le_opow_right Ordinal.omega0_pos hα_le_β
      _ ≤ γ + (ω : O) ^ β := le_add_self
      _ = α := hα_eq.symm
  · intro heps
    have hlh : lhVal α = kappaVal rows α + lhVal α := by
      have hsr := secondRecurrence_lhVal hR α (heps.symm ▸ hα)
      rwa [heps] at hsr
    have hle : kappaVal rows α + kappaVal rows α ≤ lhVal α := by
      rw [hlh]
      exact (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR hα)
    exact (laws hR).between (kappaVal_spec hR hα).2.1.1 le_self_add hle

/-- **Carlson (2016) Corollary 7.4 (Part 2 — `κ_α · ω` lower bound for epsilon `α`):**
If `α < canonicalAnswer 2` is an epsilon number (`ω^α = α`), then `κ_α * ω ≤ lh(κ_α)`
and `rows 1 (κ_α) (κ_α * ω)`. -/
theorem kappaVal_mul_omega_le_lhVal_of_epsilon (hR : presents (· ≤ 2) false rows) {α : O}
    (hα : α < canonicalAnswer 2) (heps : (ω : O) ^ α = α) :
    kappaVal rows α * ω ≤ lhVal α ∧ rows 1 (kappaVal rows α) (kappaVal rows α * ω) := by
  have hlh : lhVal α = kappaVal rows α + lhVal α := by
    have hsr := secondRecurrence_lhVal hR α (heps.symm ▸ hα)
    rwa [heps] at hsr
  have hnat : ∀ n : ℕ, kappaVal rows α * (n : O) + lhVal α = lhVal α := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_assoc, ← hlh, ih]
  have hmul : kappaVal rows α * ω ≤ lhVal α := by
    have hsup : kappaVal rows α * ω = ⨆ n : ℕ, kappaVal rows α * (n : O) := by
      rw [← Ordinal.iSup_natCast, Ordinal.mul_iSup]
    rw [hsup]
    exact ciSup_le' fun n => le_self_add.trans_eq (hnat n)
  refine ⟨hmul, (laws hR).between (kappaVal_spec hR hα).2.1.1 ?_ hmul⟩
  calc kappaVal rows α = kappaVal rows α * 1 := (mul_one _).symm
    _ ≤ kappaVal rows α * ω := mul_le_mul_right Ordinal.one_lt_omega0.le _

/-- **Carlson (2016) Corollary 7.4 (Part 3 — `canonicalAnswer 2` is an epsilon number):**
Unconditionally, `ω ^ (canonicalAnswer 2) = canonicalAnswer 2` (equivalently
`ω ^ unmarkedOrderType = unmarkedOrderType`). -/
theorem canonicalAnswer_two_epsilon :
    (ω : O) ^ (canonicalAnswer 2) = canonicalAnswer 2 := by
  have hR := RnWilken313.presents_rows
  refine le_antisymm ?_ (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  have hlim : IsSuccLimit (canonicalAnswer 2) := by
    refine ⟨not_isMin_iff.2 ⟨0, zero_lt_canonicalAnswer_two⟩, ?_⟩
    intro b hb
    have hlt : b < canonicalAnswer 2 := hb.lt
    have h1 : b + 1 < canonicalAnswer 2 := by
      have h1ca : (1 : O) < canonicalAnswer 2 := by
        have hP : (ε₀ : O) < canonicalAnswer 2 := by
          rw [← RnIndexCalibration.valueIndex_P]
          exact valueIndex_lt_answer RnIndexCalibration.Pv
        exact (Ordinal.lt_epsilon_zero.2 ⟨2, by simp [Ordinal.one_lt_omega0]⟩).trans hP
      calc b + 1 < b + canonicalAnswer 2 := (add_lt_add_iff_left b).2 h1ca
        _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp hlt
    exact hb.2 (lt_add_one b) h1
  refine (Order.isNormal_iff.1
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0)).2 _ hlim _ fun β hβ => ?_
  by_contra hgt
  have hle : canonicalAnswer 2 ≤ (ω : O) ^ β := (not_le.1 hgt).le
  have hreach : RnWilken313.rows 1 coreBound (coreBound + lhVal β + 1) :=
    coreBound_rowOne_all hR (le_self_add.trans le_self_add)
  obtain ⟨α', hα', hα'_pos, _, hβ_le_sub⟩ :=
    exists_smaller_component_ge_lhVal hR (coreBound_min1_of hR)
      (RnBeyondCore.coreBound_pos) le_rfl hβ hreach
  obtain ⟨γ', β', hα'_eq, hpow_le⟩ := exists_add_opow_last α' hα'_pos
  have hβ'_lt : β' < β := by
    have hpow_lt : (ω : O) ^ β' < (ω : O) ^ β := (hpow_le.trans_lt hα').trans_le hle
    exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 hpow_lt
  have hlh_α' : lhVal α' = kappaVal RnWilken313.rows α' + lhVal β' := by
    rw [hα'_eq]; exact lhVal_add_opow hR (hα'_eq ▸ hα')
  rw [hlh_α', Ordinal.add_sub_cancel] at hβ_le_sub
  exact (lhVal_strictMono hβ'_lt hβ).not_ge hβ_le_sub

end SecondRecurrence

/-! ### 4. Carlson §8: Theorem 8.1 (Small-Interval Recurrence) & Corollary 8.2 -/

section SmallIntervalRecurrence

variable {rows : Rows}

/-- Helper: if `α < canonicalAnswer 2` is infinite additively indecomposable (`AddIndecomp α`
and `1 < α`), then `α` is a limit ordinal and `κ_α` is a limit additively indecomposable ordinal. -/
private theorem inf_addIndecomp_props (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    IsSuccLimit α ∧ AddIndecomp (kappaVal rows α) ∧ IsSuccLimit (kappaVal rows α) := by
  obtain ⟨β, rfl⟩ := addIndecomp_iff_exists_opow.1 hInd
  have hβ0 : 0 < β := by
    by_contra h0
    have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    rw [h0', Ordinal.opow_zero] at h1α
    exact lt_irrefl 1 h1α
  have hlimα : IsSuccLimit ((ω : O) ^ β) := isSuccLimit_omega0_opow hβ0
  have hκα_ind : AddIndecomp (kappaVal rows ((ω : O) ^ β)) :=
    (kappaVal_add_indecomp_iff hR (Ordinal.opow_pos β Ordinal.omega0_pos) hα).2 hInd
  have h1κ : (1 : O) < kappaVal rows ((ω : O) ^ β) := by
    rw [← kappaVal_one hR]
    exact kappaVal_strictMono hR h1α hα
  have hlimκ : IsSuccLimit (kappaVal rows ((ω : O) ^ β)) := by
    refine ⟨not_isMin_iff.2 ⟨0, hκα_ind.1⟩, fun b hb => ?_⟩
    exact hb.2 (lt_add_one b) (addIndecomp_add_lt hκα_ind hb.lt h1κ)
  exact ⟨hlimα, hκα_ind, hlimκ⟩

/-- **Carlson (2016) Theorem 8.1 (Recurrence Theorem for Small Intervals, `ρ = 1`):**
Suppose `α < canonicalAnswer 2` is infinite additively indecomposable (`1 < α`, `AddIndecomp α`),
and `δ = κ_α * q` (`κ_α ∣ δ`). Then:
1. `[0, δ] ≰₂ [δ + 1, δ + κ_α)` (`NoRow2Across rows (κ_α * q) κ_α`), and
2. `ξ ↦ δ + ξ` is a `{≤, rows 1, rows 2}`-isomorphism from `[1, κ_α]` onto `[δ + 1, δ + κ_α]`. -/
theorem smallInterval_noRow2Across (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) :
    ∀ q : O, NoRow2Across rows (kappaVal rows α * q) (kappaVal rows α) := by
  obtain ⟨hlimα, hκα_ind, _⟩ := inf_addIndecomp_props hR h1α hα hInd
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := hκα_ind.1
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih_q =>
    rcases eq_zero_or_pos q with rfl | hq0
    · intro u hu y hy _ h2
      rw [mul_zero] at hu hy
      exact hardWall_zero hR u hu y hy (rows2_rows1 hR h2)
    · -- Induct on `γ' < κ` to show `∀ u ≤ κ * q, ¬ rows 2 u (κ * q + γ')` for `0 < γ' < κ`.
      have hstep : ∀ γ' : O, γ' < κ → 0 < γ' →
          ∀ u ≤ κ * q, ¬ rows 2 u (κ * q + γ') := by
        intro γ'
        induction γ' using WellFoundedLT.induction with
        | ind γ' ih_γ =>
          intro hγ'κ hγ'0 u hu h2
          set δ := κ * q
          -- By IH on `γ'`, `NoRow2Across rows δ γ'`, hence `[1, γ'] ≅ [δ + 1, δ + γ']`.
          have hNR2_γ' : NoRow2Across rows δ γ' := by
            intro u' hu' y hδy hy_lt h2'
            have hy_eq : δ + (y - δ) = y := Ordinal.add_sub_cancel_of_le hδy.le
            have hd0 : 0 < y - δ := by
              by_contra h0
              have h0' : y - δ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
              rw [h0', add_zero] at hy_eq
              exact hδy.ne hy_eq
            have hd_lt : y - δ < γ' := sub_lt_of_lt_add' hδy.le hy_lt
            exact ih_γ (y - δ) hd_lt (hd_lt.trans hγ'κ) hd0 u' hu' (hy_eq.symm ▸ h2')
          have hshift_γ' := mainStructuralLemma hR γ' hNR2_γ'
          -- Pick `β < α` with `γ' < lhVal β` (using `κ = ⨆_{ξ < α} lhVal ξ`).
          have hγ'_sup : γ' < ⨆ ξ : Set.Iio α, lhVal ξ.1 := by
            rwa [iSup_lhVal_eq_kappaVal_limit hR hlimα hα]
          obtain ⟨⟨β, hβα⟩, hγ'β⟩ := Ordinal.lt_iSup_iff.1 hγ'_sup
          have hβca : β < canonicalAnswer 2 := hβα.trans hα
          -- Take a code `c` with `valueIs rows 2 c (lhVal β)` and witness `f : Fin m → O`.
          obtain ⟨c, hc, hval⟩ := exists_code_valueIs_lhVal hR hβca
          obtain ⟨f, hfc, hftop⟩ := hval.1
          let m := size c
          have hm : 0 < m := hc.1
          let uf : ℕ → O := push m f (fun _ => 0)
          -- Claim 1: Cofinally many copies of `diag (tbl rows m uf)` exist below `δ = κ * q`.
          have hcofinal_δ : ∀ v < δ, ∃ z : Fin m → O,
              (∀ i, v < z i ∧ z i < δ) ∧ SameType rows m (push m z (fun _ => 0)) uf := by
            intro v hv
            let q' := v / κ
            let r := v % κ
            have hdiv : κ * q' + r = v := Ordinal.div_add_mod v κ
            have hr_lt : r < κ := Ordinal.mod_lt v hκ0.ne'
            have hq'_lt : q' < q := by
              by_contra hge
              have hle' : κ * q ≤ κ * q' := mul_le_mul_right (not_lt.1 hge) κ
              exact hv.not_ge (hle'.trans (le_self_add.trans_eq hdiv))
            have hq'1_le : q' + 1 ≤ q := Order.add_one_le_of_lt hq'_lt
            -- Pick `ξ < α` with `r < lhVal ξ`.
            have hr_sup : r < ⨆ ξ : Set.Iio α, lhVal ξ.1 := by
              rwa [iSup_lhVal_eq_kappaVal_limit hR hlimα hα]
            obtain ⟨⟨ξ, hξα⟩, hrξ⟩ := Ordinal.lt_iSup_iff.1 hr_sup
            have hξca : ξ < canonicalAnswer 2 := hξα.trans hα
            have hWξ : HardWall rows (lhVal ξ) := canonical_hardWall hR ⟨lhVal ξ, lhVal_mem hξca⟩
            have hlhξ_pos : 0 < lhVal ξ := (bot_le : (0 : O) ≤ r).trans_lt hrξ
            have hlhξ_lt : lhVal ξ < κ := lhVal_lt_kappaVal_of_lt hR hξα hα
            have hlhβ_lt : lhVal β < κ := lhVal_lt_kappaVal_of_lt hR hβα hα
            -- Define `z i = κ * q' + (lhVal ξ + f i)`.
            let z : Fin m → O := fun i => κ * q' + (lhVal ξ + f i)
            have hshift_q' := mainStructuralLemma hR κ (ih_q q' hq'_lt)
            refine ⟨z, fun i => ⟨?_, ?_⟩, ?_⟩
            · calc v = κ * q' + r := hdiv.symm
                _ < κ * q' + lhVal ξ := (add_lt_add_iff_left _).2 hrξ
                _ ≤ κ * q' + (lhVal ξ + f i) := (add_le_add_iff_left _).2 le_self_add
            · have hsum_lt : lhVal ξ + f i < κ :=
                addIndecomp_add_lt hκα_ind hlhξ_lt ((hftop.2 ⟨i, rfl⟩).trans_lt hlhβ_lt)
              calc κ * q' + (lhVal ξ + f i) < κ * q' + κ := (add_lt_add_iff_left _).2 hsum_lt
                _ = κ * (q' + 1) := by rw [mul_add, mul_one]
                _ ≤ κ * q := mul_le_mul_right hq'1_le κ
            · intro i hi j hj
              dsimp only [uf]
              rw [push_lt z _ hi, push_lt z _ hj, push_lt f _ hi, push_lt f _ hj]
              set a := lhVal ξ + f ⟨i, hi⟩
              set b := lhVal ξ + f ⟨j, hj⟩
              have ha_pos : 0 < a := hlhξ_pos.trans_le le_self_add
              have hb_pos : 0 < b := hlhξ_pos.trans_le le_self_add
              have ha_le : a ≤ κ :=
                (addIndecomp_add_lt hκα_ind hlhξ_lt ((hftop.2 ⟨⟨i, hi⟩, rfl⟩).trans_lt hlhβ_lt)).le
              have hb_le : b ≤ κ :=
                (addIndecomp_add_lt hκα_ind hlhξ_lt ((hftop.2 ⟨⟨j, hj⟩, rfl⟩).trans_lt hlhβ_lt)).le
              refine ⟨by simp only [z, add_le_add_iff_left], ?_, ?_⟩
              · by_cases hab : a ≤ b
                · rw [(hshift_q' a b ha_pos hab hb_le).1,
                    (shift_iff hR hWξ _ _ ((add_le_add_iff_left _).1 hab)).1]
                · exact iff_of_false
                    (fun h => hab ((add_le_add_iff_left _).1 (rows_le hR (by decide) h)))
                    (fun h => hab ((add_le_add_iff_left _).2 (rows_le hR (by decide) h)))
              · by_cases hab : a ≤ b
                · rw [(hshift_q' a b ha_pos hab hb_le).2,
                    (shift_iff hR hWξ _ _ ((add_le_add_iff_left _).1 hab)).2]
                · exact iff_of_false
                    (fun h => hab ((add_le_add_iff_left _).1 (rows_le hR (by decide) h)))
                    (fun h => hab ((add_le_add_iff_left _).2 (rows_le hR (by decide) h)))
          -- Build matrix `P(z, y) = diag(tbl rows m uf)(z) ∧ ∀ i < m, y < z i` (y at slot m).
          let p_gt : Mx := RnSerialCalibration.conjL
            ((List.finRange m).map fun t => .neg (.le t.val m))
          let P : Mx := .conj (diag (tbl rows m uf)) p_gt
          have hP_scope : P.inScope (m + 1) := by
            refine ⟨inScope_mono _ (RnSerialCalibration.diag_scope hm _) (by omega), ?_⟩
            apply RnSerialCalibration.conjL_scope (by omega)
            intro q' hq'
            obtain ⟨t, _, rfl⟩ := List.mem_map.1 hq'
            exact ⟨by omega, by omega⟩
          -- Claim 2: For every `v < u`, `∃ z < u, P(z, v)` (by `rows 1 u δ` reflection).
          have hr1_uδ : rows 1 u δ :=
            (laws hR).between (rows2_rows1 hR h2) hu le_self_add
          have hcofinal_u : ∀ v < u, ∃ z : Fin m → O,
              (∀ i, z i < u) ∧ ev rows P (push m z (fun _ => v)) := by
            intro v hv
            have hsig_δ : sigma rows (· ≤ 2) false δ (.neg P) [m] (fun _ => v) := by
              obtain ⟨z, hz, hSTz⟩ := hcofinal_δ v (hv.trans_le hu)
              refine ⟨z, fun i => (hz i).2, ?_⟩
              change ¬ ¬ (ev rows (diag (tbl rows m uf)) (push m z (fun _ => v)) ∧
                ev rows p_gt (push m z (fun _ => v)))
              rw [not_not]
              refine ⟨?_, ?_⟩
              · rw [eval_congr_eq hR _ (RnSerialCalibration.diag_scope hm _)
                  (w := push m z (fun _ => 0)) (fun i hi => by simp [push_lt _ _ hi])]
                exact (ev_diag _ _).2 (by
                  funext i j
                  have h := hSTz i.val i.isLt j.val j.isLt
                  simp only [tbl, h.1, h.2.1, h.2.2])
              · rw [RnSerialCalibration.ev_conjL]
                intro q' hq'
                obtain ⟨t, _, rfl⟩ := List.mem_map.1 hq'
                change ¬ (push m z (fun _ => v) t.val ≤ push m z (fun _ => v) m)
                rw [push_lt z _ t.isLt, push_ge z _ le_rfl]
                exact not_le.2 (hz t).1
            have hsig_u := (((hR.2 1 one_pos (by decide) u δ).1 hr1_uδ).2
              [m] le_rfl 1 (.neg P) (by simpa [OriginalProblems.Patterns.Matrix.inScope] using hP_scope)
              (fun _ => v) (fun i hi => hv)).2 hsig_δ
            obtain ⟨z, hz, hev⟩ := hsig_u
            exact ⟨z, hz, not_not.1 hev⟩
          -- Claim 3: Transfer `¬ sigma ... (.neg P) [1, m]` from `u` to `δ + γ'` via `rows 2 u (δ + γ')`.
          have hnot_sig_u : ¬ sigma rows (· ≤ 2) false u (.neg P) [1, m] (fun _ => 0) := by
            rintro ⟨y, hy, hforall⟩
            obtain ⟨z, hz, hev⟩ := hcofinal_u (y ⟨0, one_pos⟩) (hy ⟨0, one_pos⟩)
            apply hforall
            refine ⟨z, hz, ?_⟩
            change ¬ ¬ ev rows P (push m z (push 1 y (fun _ => 0)))
            rw [not_not]
            exact (eval_congr_eq hR P hP_scope (w := push m z (fun _ => y ⟨0, one_pos⟩)) (fun i hi => by
              by_cases him : i < m
              · simp [push_lt _ _ him]
              · have him_eq : i = m := by omega
                subst him_eq
                simp [push_ge _ _ le_rfl, push_lt _ _ one_pos])).2 hev
          have hnot_sig_top : ¬ sigma rows (· ≤ 2) false (δ + γ') (.neg P) [1, m] (fun _ => 0) := by
            have hiff := ((hR.2 2 (by decide) (by decide) u (δ + γ')).1 h2).2
              [1, m] (by simp) 0 (.neg P)
              (by simpa [OriginalProblems.Patterns.Matrix.inScope, add_comm] using hP_scope)
              (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero _))
            exact fun h => hnot_sig_u (hiff.2 h)
          -- Apply to `y 0 = δ < δ + γ'` to get a copy `z` of `f` strictly inside `(δ, δ + γ')`.
          have hex : ∃ z : Fin m → O, (∀ i, z i < δ + γ') ∧
              ev rows P (push m z (push 1 (fun _ => δ) (fun _ => 0))) := by
            by_contra hno
            apply hnot_sig_top
            refine ⟨fun _ => δ, fun _ => lt_add_of_pos_right δ hγ'0, ?_⟩
            rintro ⟨z, hz, hev⟩
            exact hno ⟨z, hz, not_not.1 hev⟩
          obtain ⟨z, hz_lt, hev_z⟩ := hex
          have hST_z : SameType rows m (push m z (fun _ => 0)) uf := by
            have hdiag : ev rows (diag (tbl rows m uf)) (push m z (fun _ => 0)) :=
              (eval_congr_eq hR _ (RnSerialCalibration.diag_scope hm _)
                (w := push m z (push 1 (fun _ => δ) (fun _ => 0)))
                (fun i hi => by simp [push_lt _ _ hi])).2 hev_z.1
            exact RnSerialCalibration.sameType_of_tbl ((ev_diag _ _).1 hdiag)
          have hz_gt_δ : ∀ i : Fin m, δ < z i := by
            intro i
            have hq' := (RnSerialCalibration.ev_conjL (rows := rows) _ _).1 hev_z.2
              (.neg (.le i.val m)) (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
            change ¬ (push m z (push 1 (fun _ => δ) (fun _ => 0)) i.val ≤
              push m z (push 1 (fun _ => δ) (fun _ => 0)) m) at hq'
            simp only [push_lt z _ i.isLt, push_ge z _ le_rfl, Nat.sub_self,
              push_lt _ _ one_pos] at hq'
            exact lt_of_not_ge hq'
          -- Pull back `g i = z i - δ` via `hshift_γ'` to get `covers rows 2 c g` below `γ'`.
          let g : Fin m → O := fun i => z i - δ
          have hg_add : ∀ i, δ + g i = z i := fun i => Ordinal.add_sub_cancel_of_le (hz_gt_δ i).le
          have hg_pos : ∀ i, 0 < g i := fun i => by
            by_contra h0
            have h0' : g i = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
            have := hg_add i; rw [h0', add_zero] at this
            exact (hz_gt_δ i).ne this
          have hg_lt : ∀ i, g i < γ' := fun i => sub_lt_of_lt_add' (hz_gt_δ i).le (hz_lt i)
          have hgc : covers rows 2 c g := by
            refine ⟨?_, ?_⟩
            · intro a b hab
              have hfa_lt_fb : f a < f b := hfc.1 hab
              have hST := (hST_z b.val b.isLt a.val a.isLt).1
              dsimp only [uf] at hST
              rw [push_lt z _ b.isLt, push_lt z _ a.isLt,
                push_lt f _ b.isLt, push_lt f _ a.isLt] at hST
              have hza_lt_zb : z a < z b := lt_of_not_ge fun hle => hfa_lt_fb.not_ge (hST.1 hle)
              rw [← hg_add a, ← hg_add b] at hza_lt_zb
              exact (add_lt_add_iff_left δ).1 hza_lt_zb
            · intro k hk a b hrf
              have hrf' : rows k (f a) (f b) := hfc.2 k hk a b hrf
              have hgab : g a ≤ g b := by
                have hfab : f a ≤ f b := rows_le hR hk hrf'
                have hST := (hST_z a.val a.isLt b.val b.isLt).1
                dsimp only [uf] at hST
                rw [push_lt z _ a.isLt, push_lt z _ b.isLt,
                  push_lt f _ a.isLt, push_lt f _ b.isLt] at hST
                have hzab : z a ≤ z b := hST.2 hfab
                rw [← hg_add a, ← hg_add b] at hzab
                exact (add_le_add_iff_left δ).1 hzab
              have hST := hST_z a.val a.isLt b.val b.isLt
              dsimp only [uf] at hST
              rw [push_lt z _ a.isLt, push_lt z _ b.isLt,
                push_lt f _ a.isLt, push_lt f _ b.isLt] at hST
              rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
              · rw [hR.1]; exact hgab
              · have hrz : rows 1 (z a) (z b) := hST.2.1.2 hrf'
                rw [← hg_add a, ← hg_add b] at hrz
                exact (hshift_γ' (g a) (g b) (hg_pos a) hgab (hg_lt b).le).1.1 hrz
              · have hrz : rows 2 (z a) (z b) := hST.2.2.2 hrf'
                rw [← hg_add a, ← hg_add b] at hrz
                exact (hshift_γ' (g a) (g b) (hg_pos a) hgab (hg_lt b).le).2.1 hrz
          have hle_top : lhVal β ≤ g ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
            apply hval.2
            refine ⟨g, hgc, ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, rfl⟩, ?_⟩
            rintro _ ⟨i, rfl⟩
            exact hgc.1.monotone (Fin.le_def.2 (by dsimp; omega))
          exact (hle_top.trans_lt (hg_lt ⟨m - 1, Nat.sub_lt hm one_pos⟩)).not_ge hγ'β.le
      intro u hu y hy hy_lt h2
      have hy_eq : κ * q + (y - κ * q) = y := Ordinal.add_sub_cancel_of_le hy.le
      have hd0 : 0 < y - κ * q := by
        by_contra h0
        have h0' : y - κ * q = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
        rw [h0', add_zero] at hy_eq
        exact hy.ne hy_eq
      exact hstep (y - κ * q) (sub_lt_of_lt_add' hy.le hy_lt) hd0 u hu (hy_eq.symm ▸ h2)

/-- **Carlson (2016) Theorem 8.1 (Isomorphism form, `ρ = 1`):**
For infinite additively indecomposable `α < canonicalAnswer 2` and any multiple `δ = κ_α * q`,
`ξ ↦ δ + ξ` is a `{≤, rows 1, rows 2}`-isomorphism from `[1, κ_α]` onto `[δ + 1, δ + κ_α]`. -/
theorem smallInterval_recurrence (hR : presents (· ≤ 2) false rows) {α : O}
    (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α) (q : O) :
    ∀ a b : O, 0 < a → a ≤ b → b ≤ kappaVal rows α →
      (rows 1 (kappaVal rows α * q + a) (kappaVal rows α * q + b) ↔ rows 1 a b) ∧
      (rows 2 (kappaVal rows α * q + a) (kappaVal rows α * q + b) ↔ rows 2 a b) :=
  mainStructuralLemma hR (kappaVal rows α) (smallInterval_noRow2Across hR h1α hα hInd q)

/-- **Carlson (2016) Corollary 8.2 (`ρ = 1`):**
For every `0 < α < canonicalAnswer 2`, there exist `δ` and `β < α` such that
`lh(κ_α) = κ_α * δ + lh(κ_β)`. -/
theorem lhVal_decomp_mul_add_lhVal (hR : presents (· ≤ 2) false rows) {α : O}
    (hα0 : 0 < α) (hα : α < canonicalAnswer 2) :
    ∃ δ : O, ∃ β < α, lhVal α = kappaVal rows α * δ + lhVal β := by
  by_cases hInfInd : 1 < α ∧ AddIndecomp α
  · obtain ⟨h1α, hInd⟩ := hInfInd
    obtain ⟨_, hκα_ind, hlimκ⟩ := inf_addIndecomp_props hR h1α hα hInd
    set κ := kappaVal rows α
    have hκ0 : 0 < κ := hκα_ind.1
    let q := lhVal α / κ
    let r := lhVal α % κ
    have hdiv : κ * q + r = lhVal α := Ordinal.div_add_mod (lhVal α) κ
    have hr_lt : r < κ := Ordinal.mod_lt (lhVal α) hκ0.ne'
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      rw [hq0, mul_zero, zero_add] at hdiv
      rw [hdiv] at hr_lt
      exact hr_lt.not_ge (kappaVal_le_lhVal hR hα)
    have hκ_le_κq : κ ≤ κ * q := by
      calc κ = κ * 1 := (mul_one κ).symm
        _ ≤ κ * q := mul_le_mul_right (Order.one_le_iff_pos.2 hq_pos) κ
    rcases eq_zero_or_pos r with hr0 | hr_pos
    · refine ⟨q, 0, hα0, ?_⟩
      rw [lhVal_zero, add_zero, ← hdiv, hr0, add_zero]
    · have hr_core : r < coreBound := hr_lt.trans (kappaVal_lt_coreBound hR hα)
      obtain ⟨β, hβca, hκβ_le, hr_le_lhβ⟩ := exists_kappaIndex_component_of_lt_coreBound hR hr_core
      have hβ_lt_α : β < α := by
        by_contra hge
        have h1 : κ ≤ lhVal α := kappaVal_le_lhVal hR hα
        have h2 : lhVal α ≤ lhVal β := by
          rcases (not_lt.1 hge).lt_or_eq with hlt | rfl
          · exact (lhVal_strictMono hlt hβca).le
          · exact le_rfl
        have h3 : kappaVal rows β ≤ r := hκβ_le
        have h4 : κ ≤ kappaVal rows β := by
          rcases (not_lt.1 hge).lt_or_eq with hlt | rfl
          · exact (kappaVal_strictMono hR hlt hβca).le
          · exact le_rfl
        exact hr_lt.not_ge (h4.trans h3)
      refine ⟨q, β, hβ_lt_α, ?_⟩
      suffices hreq : r = lhVal β by rw [← hreq, hdiv]
      by_contra hne
      have hr_lt_lhβ : r < lhVal β := lt_of_le_of_ne hr_le_lhβ hne
      have hr1_le_lhβ : r + 1 ≤ lhVal β := Order.add_one_le_of_lt hr_lt_lhβ
      have hr1_le_κ : r + 1 ≤ κ := by
        have h1κ : (1 : O) < κ := by
          rw [← kappaVal_one hR]; exact kappaVal_strictMono hR h1α hα
        exact (addIndecomp_add_lt hκα_ind hr_lt h1κ).le
      have hκβ_pos : 0 < kappaVal rows β := by
        by_contra h0
        have hκ0' : kappaVal rows β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
        have hβ0 : β = 0 := by
          by_contra hne0
          have h1 := kappaVal_strictMono hR (pos_iff_ne_zero.2 hne0) hβca
          rw [kappaVal_zero hR, hκ0'] at h1
          exact lt_irrefl 0 h1
        rw [hβ0, lhVal_zero] at hr_le_lhβ
        exact hr_pos.not_ge hr_le_lhβ
      have hr1_β : rows 1 (kappaVal rows β) (r + 1) :=
        (laws hR).between (kappaVal_spec hR hβca).2.1.1 (hκβ_le.trans le_self_add) hr1_le_lhβ
      have hr1_shift : rows 1 (κ * q + kappaVal rows β) (κ * q + (r + 1)) :=
        (smallInterval_recurrence hR h1α hα hInd q
          (kappaVal rows β) (r + 1) hκβ_pos (hκβ_le.trans le_self_add) hr1_le_κ).1.2 hr1_β
      have hr1_κ : rows 1 κ (κ * q + kappaVal rows β) :=
        (laws hR).between (kappaVal_spec hR hα).2.1.1
          (hκ_le_κq.trans le_self_add) (by rw [← hdiv]; exact (add_le_add_iff_left _).2 hκβ_le)
      have hr1_top : rows 1 κ (lhVal α + 1) := by
        rw [← add_assoc, hdiv] at hr1_shift
        exact (laws hR).trans hr1_κ hr1_shift
      exact (lt_add_one (lhVal α)).not_ge ((kappaVal_spec hR hα).2.1.2 hr1_top)
  · rcases (Order.one_le_iff_pos.2 hα0).eq_or_lt with h1 | h1α
    · subst h1
      refine ⟨1, 0, zero_lt_one, ?_⟩
      rw [mul_one, lhVal_zero, add_zero, kappaVal_one hR, ← Nat.cast_one, lhVal_nat 1, Nat.cast_one]
    · have hnotInd : ¬ AddIndecomp α := fun h => hInfInd ⟨h1α, h⟩
      obtain ⟨γ, β, hα_eq, hpow_le⟩ := exists_add_opow_last α hα0
      have hpow_lt : (ω : O) ^ β < α := by
        rcases hpow_le.lt_or_eq with hlt | heq
        · exact hlt
        · exact absurd (heq ▸ addIndecomp_opow_omega β) hnotInd
      have hβ_lt : β < α := (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans_lt hpow_lt
      refine ⟨1, β, hβ_lt, ?_⟩
      rw [mul_one, hα_eq]
      exact lhVal_add_opow hR (hα_eq ▸ hα)

end SmallIntervalRecurrence

/-! ### 5. Concrete Closed-Form Calibrations, `R1Calculator` Checks, and Candidate A Corollaries -/

section CalibrationsAndCandidateA

variable {rows : Rows}

/-- Since `canonicalAnswer 2` is an epsilon number, `β < canonicalAnswer 2 → ω^β < canonicalAnswer 2`. -/
theorem opow_lt_canonicalAnswer_two {β : O} (hβ : β < canonicalAnswer 2) :
    (ω : O) ^ β < canonicalAnswer 2 := by
  rw [← canonicalAnswer_two_epsilon]
  exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ

/-- `ω < canonicalAnswer 2`. -/
theorem omega_lt_canonicalAnswer_two : (ω : O) < canonicalAnswer 2 := by
  refine lt_canonicalAnswer_of_le_eps0 (Ordinal.lt_epsilon_zero.2 ⟨3, ?_⟩).le
  change (ω : O) < (ω : O) ^ (ω : O) ^ (ω : O) ^ (0 : O)
  rw [Ordinal.opow_zero, Ordinal.opow_one]
  conv_lhs => rw [← Ordinal.opow_one (ω : O)]
  exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 Ordinal.one_lt_omega0

/-- Every finite ordinal is strictly below `canonicalAnswer 2`. -/
theorem nat_lt_canonicalAnswer_two (n : ℕ) : (n : O) < canonicalAnswer 2 :=
  (Ordinal.natCast_lt_omega0 n).trans omega_lt_canonicalAnswer_two

/-- For every `n : ℕ`, `lh(κ_{ω^n}) = κ_{ω^n} + n` in pure `R₂`. -/
theorem lhVal_omega_opow_nat (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    lhVal ((ω : O) ^ (n : O)) = kappaVal rows ((ω : O) ^ (n : O)) + (n : O) := by
  rw [secondRecurrence_lhVal hR (n : O) (opow_lt_canonicalAnswer_two (nat_lt_canonicalAnswer_two n)),
    lhVal_nat n]

/-- `lh(κ_{ω^ω}) = κ_{ω^ω} + ω + 1` in pure `R₂`. -/
theorem lhVal_omega_opow_omega (hR : presents (· ≤ 2) false rows) :
    lhVal ((ω : O) ^ (ω : O)) = kappaVal rows ((ω : O) ^ (ω : O)) + ω + 1 := by
  rw [secondRecurrence_lhVal hR ω (opow_lt_canonicalAnswer_two omega_lt_canonicalAnswer_two),
    lhVal_omega, add_assoc]

/-- At `ε₀` (`ω^ε₀ = ε₀`), `lh(κ_{ε₀}) = κ_{ε₀} + lh(κ_{ε₀})` and `κ_{ε₀} * ω ≤ lh(κ_{ε₀})`,
consistent with `κ_{ε₀} = ε₀` and `lh(κ_{ε₀}) = ε₀ * (ω + 1)`. -/
theorem lhVal_eps0_epsilon_laws (hR : presents (· ≤ 2) false rows) :
    lhVal ε₀ = kappaVal rows ε₀ + lhVal ε₀ ∧
    rows 1 (kappaVal rows ε₀) (kappaVal rows ε₀ + kappaVal rows ε₀) ∧
    kappaVal rows ε₀ * ω ≤ lhVal ε₀ := by
  have hε : (ε₀ : O) < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0 le_rfl
  have hε_pos : (0 : O) < ε₀ := Ordinal.lt_epsilon_zero.2 ⟨1, by simp⟩
  have hdouble : rows 1 (kappaVal rows ε₀) (kappaVal rows ε₀ + kappaVal rows ε₀) := by
    have hle : kappaVal rows ε₀ + kappaVal rows ε₀ ≤ lhVal ε₀ := by
      rw [kappaVal_eps0 hR, lhVal_eps0]
      calc (ε₀ : O) + ε₀ = ε₀ * ((2 : ℕ) : O) := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        _ ≤ ε₀ * (ω + 1) := mul_le_mul_right
            (((Ordinal.natCast_lt_omega0 2).le).trans le_self_add) ε₀
    exact (laws hR).between (kappaVal_spec hR hε).2.1.1 le_self_add hle
  have heps : (ω : O) ^ (ε₀ : O) = ε₀ :=
    (kappaVal_rowOne_double_iff_epsilon hR hε_pos hε).1 hdouble
  have hsr := secondRecurrence_lhVal hR ε₀ (heps.symm ▸ hε)
  rw [heps] at hsr
  exact ⟨hsr, hdouble, (kappaVal_mul_omega_le_lhVal_of_epsilon hR hε heps).1⟩

/-- **Candidate A (`RnEncoderRawBLP`) corollary 1:**
For any raw BLP pattern `p` and `v : canonicalRange 2` with `HasValueRaw 2 p v` and
`HasRankRaw p (γ + ω^β)` (where `γ + ω^β < canonicalAnswer 2`),
`v.val = κ_{γ + ω^β} + lh(κ_β)`. -/
theorem hasValueRaw_val_add_opow (hR : presents (· ≤ 2) false rows)
    {p} {v : canonicalRange 2} {γ β : O}
    (hv : LogicUnity.CrossRepo.RnEncoderRawBLP.HasValueRaw 2 p v)
    (hr : LogicUnity.TrackA.Raw.HasRankRaw p (γ + (ω : O) ^ β))
    (hca : γ + (ω : O) ^ β < canonicalAnswer 2) :
    v.val = kappaVal rows (γ + (ω : O) ^ β) + lhVal β := by
  let w : canonicalRange 2 := ⟨lhVal (γ + (ω : O) ^ β), lhVal_mem hca⟩
  have hw_idx : valueIndex w = γ + (ω : O) ^ β := by
    have h := lhVal_valueIndex w
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (lhVal_strictMono hlt hca).ne h
    · exact (lhVal_strictMono hgt (valueIndex_lt_answer w)).ne h.symm
  have hw_val : LogicUnity.CrossRepo.RnEncoderRawBLP.HasValueRaw 2 p w :=
    (LogicUnity.CrossRepo.RnEncoderRawBLP.hasValueRaw_iff p w).2 (hw_idx.symm ▸ hr)
  have hveq : v = w := LogicUnity.CrossRepo.RnEncoderRawBLP.hasValueRaw_unique hv hw_val
  rw [hveq]
  exact lhVal_add_opow hR hca

/-- **Candidate A (`RnEncoderRawBLP`) corollary 2:**
For any `InF4` Candidate A term `t` whose Cantor normal form ends in `γ + ω^β`
(`t.eval.val = γ + ω^β`), its canonical `R₂` value `inF4Encoder t ht` satisfies
`(inF4Encoder t ht).val = κ_{γ + ω^β} + lh(κ_β)`. -/
theorem inF4Encoder_val_add_opow (hR : presents (· ≤ 2) false rows)
    {t : LogicUnity.CrossRepo.DeepItems.Roots}
    (ht : LogicUnity.CrossRepo.DeepTermCompare4.InF4 t = true) {γ β : O}
    (heq : t.eval.val = γ + (ω : O) ^ β) :
    (LogicUnity.CrossRepo.RnEncoderRawBLP.inF4Encoder t ht).val =
      kappaVal rows (γ + (ω : O) ^ β) + lhVal β := by
  have hlt : γ + (ω : O) ^ β < canonicalAnswer 2 := by
    rw [← heq, ← LogicUnity.CrossRepo.RnEncoderRawBLP.valueIndex_inF4Encoder t ht]
    exact valueIndex_lt_answer _
  rw [← lhVal_valueIndex (LogicUnity.CrossRepo.RnEncoderRawBLP.inF4Encoder t ht),
    LogicUnity.CrossRepo.RnEncoderRawBLP.valueIndex_inF4Encoder t ht, heq]
  exact lhVal_add_opow hR hlt

/-- **Candidate A (`RnEncoderRawBLP`) corollary 3 (Corollary 8.2 decomposition for `InF4`):**
For any `InF4` term `t` with `0 < t.eval.val`, there exist `δ` and `β < t.eval.val` such that
`(inF4Encoder t ht).val = κ_{t.eval.val} * δ + lh(κ_β)`. -/
theorem inF4Encoder_val_decomp (hR : presents (· ≤ 2) false rows)
    {t : LogicUnity.CrossRepo.DeepItems.Roots}
    (ht : LogicUnity.CrossRepo.DeepTermCompare4.InF4 t = true)
    (hpos : 0 < t.eval.val) :
    ∃ δ : O, ∃ β < t.eval.val,
      (LogicUnity.CrossRepo.RnEncoderRawBLP.inF4Encoder t ht).val =
        kappaVal rows t.eval.val * δ + lhVal β := by
  have hlt : t.eval.val < canonicalAnswer 2 := by
    rw [← LogicUnity.CrossRepo.RnEncoderRawBLP.valueIndex_inF4Encoder t ht]
    exact valueIndex_lt_answer _
  rw [← lhVal_valueIndex (LogicUnity.CrossRepo.RnEncoderRawBLP.inF4Encoder t ht),
    LogicUnity.CrossRepo.RnEncoderRawBLP.valueIndex_inF4Encoder t ht]
  exact lhVal_decomp_mul_add_lhVal hR hpos hlt

/-! #### `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : ONote := .oadd .zero 1 .zero
private def nTwo : ONote := .oadd .zero 2 .zero
private def nThree : ONote := .oadd .zero 3 .zero
private def nFour : ONote := .oadd .zero 4 .zero
private def nOmega : ONote := .oadd nOne 1 .zero
private def nOmegaP1 : ONote := .oadd nOne 1 nOne
private def nOmegaP2 : ONote := .oadd nOne 1 nTwo
private def nOmegaSq : ONote := .oadd nTwo 1 .zero
private def nOmegaSqP2 : ONote := .oadd nTwo 1 nTwo
private def nOmegaSqPlusOmega : ONote := .oadd nTwo 1 nOmega
private def nOmegaSqPlusOmegaP1 : ONote := .oadd nTwo 1 nOmegaP1
private def nOmegaSqPlusOmegaP2 : ONote := .oadd nTwo 1 nOmegaP2
private def nOmegaCube : ONote := .oadd nThree 1 .zero
private def nOmegaCubeP3 : ONote := .oadd nThree 1 nThree
private def nOmegaCubeP4 : ONote := .oadd nThree 1 nFour
private def nOmegaP3 : ONote := .oadd nOne 1 nThree
private def nOmegaPowOmegaP1 : ONote := .oadd nOmegaP1 1 .zero
private def nOmegaPowOmegaP1End : ONote := .oadd nOmegaP1 1 nOmegaP2
private def nOmegaPowOmegaP1Over : ONote := .oadd nOmegaP1 1 nOmegaP3
private def nOmegaPowOmegaSq : ONote := .oadd nOmegaSq 1 .zero
private def nOmegaPowOmegaSqEnd : ONote := .oadd nOmegaSq 1 nOmegaSqP2
private def nOmegaPowOmegaSqOver : ONote := .oadd nOmegaSq 1 (.oadd nTwo 1 nThree)

/-- `lh(ω³) = ω³ + 3` (`lh(κ_{ω^3}) = κ_{ω^3} + lh(κ_3)`). -/
theorem r1calc_omegaCube :
    endpoint nOmegaCube = nOmegaCubeP3 ∧
    intervalCheck ⟨nOmegaCube, by decide⟩ ⟨nOmegaCubeP3, by decide⟩ = true ∧
    intervalCheck ⟨nOmegaCube, by decide⟩ ⟨nOmegaCubeP4, by decide⟩ = false := by decide

/-- `lh(ω² + ω) = ω² + ω + 1` (Corollary 7.3 with `γ = ω²`, `β = 1`, `lh(κ_1) = 1`). -/
theorem r1calc_omegaSqPlusOmega :
    endpoint nOmegaSqPlusOmega = nOmegaSqPlusOmegaP1 ∧
    intervalCheck ⟨nOmegaSqPlusOmega, by decide⟩ ⟨nOmegaSqPlusOmegaP1, by decide⟩ = true ∧
    intervalCheck ⟨nOmegaSqPlusOmega, by decide⟩ ⟨nOmegaSqPlusOmegaP2, by decide⟩ = false := by
  decide

/-- `lh(ω^(ω + 1)) = ω^(ω + 1) + ω + 2` (Theorem 7.2 with `β = ω + 1`, `lh(κ_{ω+1}) = ω + 2`). -/
theorem r1calc_omegaPowOmegaP1 :
    endpoint nOmegaPowOmegaP1 = nOmegaPowOmegaP1End ∧
    intervalCheck ⟨nOmegaPowOmegaP1, by decide⟩ ⟨nOmegaPowOmegaP1End, by decide⟩ = true ∧
    intervalCheck ⟨nOmegaPowOmegaP1, by decide⟩ ⟨nOmegaPowOmegaP1Over, by decide⟩ = false := by
  decide

/-- `lh(ω^(ω²)) = ω^(ω²) + ω² + 2` (Theorem 7.2 with `β = ω²`, `lh(κ_{ω²}) = ω² + 2`). -/
theorem r1calc_omegaPowOmegaSq :
    endpoint nOmegaPowOmegaSq = nOmegaPowOmegaSqEnd ∧
    intervalCheck ⟨nOmegaPowOmegaSq, by decide⟩ ⟨nOmegaPowOmegaSqEnd, by decide⟩ = true ∧
    intervalCheck ⟨nOmegaPowOmegaSq, by decide⟩ ⟨nOmegaPowOmegaSqOver, by decide⟩ = false := by
  decide

end R1CalculatorChecks

end CalibrationsAndCandidateA

end LogicUnity.CrossRepo.RnCarlsonRecurrence

#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.mainStructuralLemma
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.min1_shift_iff
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.firstRecurrence_iso
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.kappaVal_add_indecomp_iff
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.exists_kappaIndex_component_of_lt_coreBound
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.lh_eq_add_lhVal_of_noRow2Across
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.secondRecurrence_lhVal
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.secondRecurrence_iso
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.lhVal_add_opow
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.kappaVal_rowOne_double_iff_epsilon
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.kappaVal_mul_omega_le_lhVal_of_epsilon
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.canonicalAnswer_two_epsilon
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.smallInterval_noRow2Across
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.smallInterval_recurrence
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.lhVal_decomp_mul_add_lhVal
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.lhVal_omega_opow_nat
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.lhVal_omega_opow_omega
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.lhVal_eps0_epsilon_laws
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.hasValueRaw_val_add_opow
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.inF4Encoder_val_add_opow
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.inF4Encoder_val_decomp
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.r1calc_omegaCube
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.r1calc_omegaSqPlusOmega
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.r1calc_omegaPowOmegaP1
#print axioms LogicUnity.CrossRepo.RnCarlsonRecurrence.r1calc_omegaPowOmegaSq
