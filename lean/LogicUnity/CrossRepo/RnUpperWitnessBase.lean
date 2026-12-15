import LogicUnity.CrossRepo.RnSigmaOmegaOmega
import LogicUnity.CrossRepo.RnSharedExactShift
import LogicUnity.CrossRepo.RnKappaIndex

/-!
# Reaching roots: constant atoms and block isomorphisms below `ε_(ω^m)` (pure R₂)

Lane: claudep, upper witness (U₁).  Draft: `notes/drafts/I1-RN-UPPER-WITNESS-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.

The level bound of A-R1082 (`RnSigmaOmegaOmega.epsilon_omega_pow_le_source`) says that a
row-two pair `u <₂ y` whose source reaches `y + m` has `ε_(ω^m) ≤ u`.  Below `ε_(ω^m)` this
turns every row-two atom next to a far-reaching root into a known *false* atom, whatever the
row-two structure is elsewhere.  The general laws:

* `not_rows2_of_reach_m`: `u < ε_(ω^m)`, `u < y`, `u ≤₁ y + m` ⇒ `¬ u <₂ y`.
* `root_atoms`: if `L < ε_(ω^m)` reaches `L + o + m`, every `u < L` has
  `u ≤₁ L + o ↔ u ≤₁ L` and `¬ u <₂ L + o`.
* `constAbove_of_reach`: such a root is a constant-atom wall (`RnSharedExact.ConstAbove`).
* **`blockIso`**: two roots `X, Y < ε_(ω^m)` reaching `X + B + m`, `Y + B + m` have
  `[X, X + B] ≅ [Y, Y + B]` for rows one and two (via `RnSharedExact.iso_of_zeroC`).
* `blockIso_lt`: the same for all offsets below a limit `E` when both roots reach every
  `X + c`, `Y + c`, `c < E`.
* `reach_closed_block`: a root reaching every `L + c`, `c < E` (`E` a limit), reaches `L + E`.
-/

namespace LogicUnity.CrossRepo.RnUpperWitness

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open scoped Ordinal

variable {rows : Rows}

theorem rows1_between' (hR : presents (· ≤ 2) false rows) {a b c : Ord} (hab : a ≤ b)
    (hbc : b ≤ c) (h : rows 1 a c) : rows 1 a b :=
  Proofs.N61.rowOne_between hR (show (1 : ℕ) ≤ 2 by decide) hab hbc h

theorem rows1_trans' (hR : presents (· ≤ 2) false rows) {a b c : Ord} (hab : rows 1 a b)
    (hbc : rows 1 b c) : rows 1 a c :=
  RnKappaIndex.rows1_trans hR hab hbc

/-- **Exclusion, local form.** Below `ε_(ω^m)` no source reaching `m` past its target is a
row-two source. -/
theorem not_rows2_of_reach_m (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m)
    {u y : Ord} (hu : u < ε_ (ω ^ (m : Ord))) (huy : u < y) (h1 : rows 1 u (y + (m : Ord))) :
    ¬ rows 2 u y := fun h2 =>
  absurd (RnSigmaOmegaOmega.epsilon_omega_pow_le_source hR hm huy h2 h1) (not_le.2 hu)

/-- Atoms of a low point with a point of a reaching root's block. -/
theorem root_atoms (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m) {L o u : Ord}
    (hL : L < ε_ (ω ^ (m : Ord))) (hLr : rows 1 L (L + o + (m : Ord))) (hu : u < L) :
    (rows 1 u (L + o) ↔ rows 1 u L) ∧ ¬ rows 2 u (L + o) := by
  have hLo : rows 1 L (L + o) :=
    rows1_between' hR le_self_add le_self_add hLr
  refine ⟨⟨fun h => rows1_between' hR hu.le le_self_add h, fun h => rows1_trans' hR h hLo⟩, ?_⟩
  intro h2
  have h1 : rows 1 u (L + o) := rows2_rows1 hR h2
  have huL : rows 1 u L := rows1_between' hR hu.le le_self_add h1
  have hreach : rows 1 u (L + o + (m : Ord)) := rows1_trans' hR huL hLr
  exact not_rows2_of_reach_m hR hm (hu.trans hL) (hu.trans_le le_self_add) hreach h2

/-- A root reaching `X + B + m` below `ε_(ω^m)` is a constant-atom wall on `[X, X + B)`. -/
theorem constAbove_of_reach (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m)
    {X B : Ord} (hX : X < ε_ (ω ^ (m : Ord))) (hXr : rows 1 X (X + B + (m : Ord))) :
    ConstAbove rows X B := by
  have key : ∀ u < X, ∀ y, X ≤ y → y < X + B →
      (rows 1 u y ↔ rows 1 u X) ∧ ¬ rows 2 u y := by
    intro u hu y hy hy'
    have ey : X + (y - X) = y := Ordinal.add_sub_cancel_of_le hy
    have hr : rows 1 X (X + (y - X) + (m : Ord)) := by
      rw [ey]
      exact rows1_between' hR (hy.trans le_self_add)
        (add_le_add hy'.le le_rfl) hXr
    have := root_atoms hR hm hX hr hu
    rwa [ey] at this
  intro u hu y z hy hy' hz hz'
  obtain ⟨hy1, hy2⟩ := key u hu y hy hy'
  obtain ⟨hz1, hz2⟩ := key u hu z hz hz'
  exact ⟨hy1.trans hz1.symm, iff_of_false hy2 hz2⟩

/-- Zero atoms of a reaching root below `ε_(ω^m)`. -/
theorem zero_atoms_of_reach (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m)
    {X B c : Ord} (hX : X < ε_ (ω ^ (m : Ord))) (hXr : rows 1 X (X + B + (m : Ord)))
    (hc : c ≤ B) : rows 1 X (X + c) ∧ (rows 2 X (X + c) ↔ c = 0) := by
  have hcm : X + c + (m : Ord) ≤ X + B + (m : Ord) :=
    add_le_add (add_le_add le_rfl hc) le_rfl
  refine ⟨rows1_between' hR le_self_add (le_self_add.trans hcm) hXr, ?_⟩
  rcases eq_zero_or_pos c with rfl | hc0
  · simp only [add_zero, iff_true]
    exact rows_refl hR two_pos le_rfl X
  · refine iff_of_false ?_ hc0.ne'
    exact not_rows2_of_reach_m hR hm hX (lt_add_pos X hc0)
      (rows1_between' hR (le_self_add.trans le_self_add) hcm hXr)

/-- **Block isomorphism law.** Two roots below `ε_(ω^m)` that reach `m` past `X + B`,
`Y + B` have isomorphic blocks `[X, X + B] ≅ [Y, Y + B]` (rows one and two). -/
theorem blockIso (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m) {X Y B : Ord}
    (hX : X < ε_ (ω ^ (m : Ord))) (hY : Y < ε_ (ω ^ (m : Ord)))
    (hXr : rows 1 X (X + B + (m : Ord))) (hYr : rows 1 Y (Y + B + (m : Ord))) :
    IsoBelow rows X Y (B + 1) := by
  apply iso_of_zeroC hR (constAbove_of_reach hR hm hX hXr) (constAbove_of_reach hR hm hY hYr)
  intro c hc _
  obtain ⟨hx1, hx2⟩ := zero_atoms_of_reach hR hm hX hXr hc
  obtain ⟨hy1, hy2⟩ := zero_atoms_of_reach hR hm hY hYr hc
  exact ⟨iff_of_true hx1 hy1, hx2.trans hy2.symm⟩

/-- Natural offsets stay below a limit. -/
theorem add_nat_lt {E : Ord} (hlim : ∀ o < E, o + 1 < E) {o : Ord} (ho : o < E) :
    ∀ n : ℕ, o + (n : Ord) < E
  | 0 => by simpa using ho
  | n + 1 => by
      have := hlim _ (add_nat_lt hlim ho n)
      rwa [Nat.cast_succ, ← add_assoc]

/-- Block isomorphism on all offsets below a limit `E`. -/
theorem blockIso_lt (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m) {X Y E : Ord}
    (hlim : ∀ o < E, o + 1 < E)
    (hX : X < ε_ (ω ^ (m : Ord))) (hY : Y < ε_ (ω ^ (m : Ord)))
    (hXr : ∀ c < E, rows 1 X (X + c)) (hYr : ∀ c < E, rows 1 Y (Y + c)) :
    IsoBelow rows X Y E := by
  intro a c hac hc
  have hcm : c + (m : Ord) < E := add_nat_lt hlim hc m
  have hI := blockIso hR hm hX hY (B := c) (by rw [add_assoc]; exact hXr _ hcm)
    (by rw [add_assoc]; exact hYr _ hcm)
  exact hI a c hac (lt_add_one c)

/-- A root reaching every point of its block below a limit `E` reaches the block end. -/
theorem reach_closed_block (hR : presents (· ≤ 2) false rows) {L E : Ord}
    (hlim : ∀ o < E, o + 1 < E) (hE : 0 < E) (hr : ∀ c < E, rows 1 L (L + c)) :
    rows 1 L (L + E) := by
  apply RnKappaIndex.rows1_closed hR le_self_add
  intro α hα
  by_cases hαL : α < L
  · exact ⟨L + 0, by simpa using hαL, by simpa using lt_add_pos L hE, by simpa using hr 0 hE⟩
  · have hle : L ≤ α := not_lt.1 hαL
    have e : L + (α - L) = α := Ordinal.add_sub_cancel_of_le hle
    have hlt : α - L < E := by
      rw [← add_lt_add_iff_left L, e]; exact hα
    refine ⟨L + (α - L + 1), ?_, ?_, hr _ (hlim _ hlt)⟩
    · conv_lhs => rw [← e]
      exact (add_lt_add_iff_left L).2 (lt_add_one _)
    · exact (add_lt_add_iff_left L).2 (hlim _ hlt)

end LogicUnity.CrossRepo.RnUpperWitness

#print axioms LogicUnity.CrossRepo.RnUpperWitness.not_rows2_of_reach_m
#print axioms LogicUnity.CrossRepo.RnUpperWitness.constAbove_of_reach
#print axioms LogicUnity.CrossRepo.RnUpperWitness.blockIso
#print axioms LogicUnity.CrossRepo.RnUpperWitness.blockIso_lt
#print axioms LogicUnity.CrossRepo.RnUpperWitness.reach_closed_block
