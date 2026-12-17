import LogicUnity.CrossRepo.RnCarlsonIncompressible
import LogicUnity.CrossRepo.RnRowKComponents
import R1Calculator.Correctness

/-!
# Carlson (2016) *Structural Properties of `R₂`, Part I* (§3 Deferred Sub-Clauses)

Formalizes unconditionally in Lean 4 against `OriginalProblems.Patterns.presents (· ≤ 2) false rows`
(`ρ = 1`, pure `R₂`) the six deferred sub-clauses of Timothy J. Carlson,
*Structural Properties of `R₂`, Part I* (arXiv:1603.02106, §3):

1. **Lemma 3.2 (`lemma_3_2_1`, `lemma_3_2_2`)**: Equivalence of the `X ∪ Y`-closed and
   separate `X`-closed / `Y`-closed covering definitions of `Rel1` (`≤₁`) and `Rel2Down` (`≤₂↓`)
   for `ρ = 1`, plus forward bridges `rows1_imp_rel1` and `rows2_imp_rel2Down` from
   `presents (· ≤ 2) false rows`. (The converse from positive coverings back to `Σ₁`/`Σ₂`
   reflection is cited in Carlson 2016 p. 11 as "this will be established elsewhere" and is not
   claimed here.)
2. **Lemma 3.5(1) (`lemma_3_5_1`, `lemma_3_5_1_rows`)**: Cofinal covering pullbacks below `α`
   for `Rel1` (and directly from `rows 1 α β`).
3. **Lemma 3.6(2) (`lemma_3_6_2`)**: If `α <₂ β <₂ γ` in `presents (· ≤ 2) false rows`, then
   `{δ | α <₂ δ}` is cofinal in `γ` (proved unconditionally via `Σ₁` pullback from `β ≤₁ γ`
   followed by `Π₂` pushforward along `rows 2 β γ`).
4. **Lemma 3.7(2) (`lemma_3_7_2`)**: `Rel2` respects `rows 1`:
   `rows 1 α β → rows 1 β γ → Rel2 rows α γ → Rel2 rows α β`.
5. **Lemma 3.7(4) (`lemma_3_7_4_rel2Down`)**: `Rel2Down rows` is a partial order on `Ord`
   (including full transitivity via Carlson's `α ∈ Y_lo` splitting argument).
6. **Lemma 3.8(1) (`lemma_3_8_1_rel1`, `lemma_3_8_1_rel2`, `lemma_3_8_1_rows1`)**:
   Diagonal limit closure for `Rel1` (`k = 1`), full `Rel2` (`k = 2`), and `rows 1`.
7. **`R1Calculator` `< ε₀` checks** (`endpoint`, `intervalCheck`, `by decide`) on `NONote`.
-/

namespace LogicUnity.CrossRepo.RnCarlson2016BasicLemmasDeferred

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Order (IsSuccLimit)
open LogicUnity.CrossRepo.RnCarlsonIncompressible (IsCovering IsIsoOn isCovering_id)
open LogicUnity.CrossRepo.RnSerialCalibration (rows_le rows2_rows1)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnRowKComponents
open R1Calculator R1Calculator.PureR1
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### Section 1: Pure-`R₂` (`ρ = 1`) Covering Relations -/

/-- `h` is a covering of `X ∪ Y` fixing `X` pointwise. -/
def CoversFixed (rows : Rows) (X Y : Finset O) (h : O → O) : Prop :=
  IsCovering rows (X ∪ Y) h ∧ ∀ x ∈ X, h x = x

/-- `X ∪ Y'` covers `X ∪ Y` via a covering `h` fixing `X` pointwise and mapping `Y` onto `Y'`. -/
def SetCoversFixed (rows : Rows) (X Y Y' : Finset O) : Prop :=
  ∃ h : O → O, CoversFixed rows X Y h ∧ Y.image h = Y'

/-- The image sets `Y'` covering `X ∪ Y` (fixing `X`) occur cofinally below `α`. -/
def CofinalCovers (rows : Rows) (X Y : Finset O) (α : O) : Prop :=
  ∀ u < α, ∃ Y' : Finset O, (∀ y' ∈ Y', u < y' ∧ y' < α) ∧ SetCoversFixed rows X Y Y'

/-- For `ρ = 1`, every finite set of ordinals is closed and every ordinal is divisible by `ρ`. -/
def IsClosed1 (_S : Finset O) : Prop := True

/-- Carlson (2016) Def 2.10 pure-`R₂` (`ρ = 1`) covering relation `α ≤₁ β`. -/
def Rel1 (rows : Rows) (α β : O) : Prop :=
  α ≤ β ∧ ∀ (X Y : Finset O),
    (∀ x ∈ X, x < α) → (∀ y ∈ Y, α ≤ y ∧ y < β) →
    ∃ h : O → O, CoversFixed rows X Y h ∧
      (∀ x ∈ X, ∀ y ∈ Y, x < h y) ∧
      (∀ y ∈ Y, h y < α)

/-- Carlson (2016) Def 2.11 pure-`R₂` (`ρ = 1`) relation `α ≤₂↓ β`. -/
def Rel2Down (rows : Rows) (α β : O) : Prop :=
  α ≤ β ∧ ∀ (X Y : Finset O),
    (∀ x ∈ X, x < α) → (∀ y ∈ Y, α ≤ y ∧ y < β) →
    ∃ h : O → O, CoversFixed rows X Y h ∧
      (∀ x ∈ X, ∀ y ∈ Y, x < h y) ∧
      (∀ y ∈ Y, h y < α) ∧
      (∀ y ∈ Y, rows 1 y β → rows 1 (h y) α)

/-- Carlson (2016) Def 2.11 pure-`R₂` (`ρ = 1`) relation `α ≤₂↑ β`. -/
def Rel2Up (rows : Rows) (α β : O) : Prop :=
  α ≤ β ∧ ∀ (X Y : Finset O),
    (∀ x ∈ X, x < α) → (∀ y ∈ Y, y < α) →
    (∀ x ∈ X, ∀ y ∈ Y, x < y) →
    CofinalCovers rows X Y α → CofinalCovers rows X Y β

/-- Carlson (2016) Def 2.10 combined relation `α ≤₂ β ↔ α ≤₂↓ β ∧ α ≤₂↑ β`. -/
def Rel2 (rows : Rows) (α β : O) : Prop :=
  Rel2Down rows α β ∧ Rel2Up rows α β

/-! ### Section 1b: Basic `presents` and `OriginalProblems.Patterns.Matrix` helpers -/

private theorem row1_refl_zero_eq {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {β : O} (h1 : rows 1 0 β) : β = 0 := by
  by_contra hne
  have hpos : 0 < β := pos_iff_ne_zero.mpr hne
  have hiff := (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) 0 β).mp h1
  have hsat : sigma rows (fun x => x ≤ 2) false β (OriginalProblems.Patterns.Matrix.neg (.le 0 0)) [1] (fun _ => 0) :=
    ⟨fun _ => 0, fun _ => hpos, by simp [sigma, OriginalProblems.Patterns.Matrix.eval]⟩
  obtain ⟨x, hx0, _⟩ := (hiff.2 [1] (by decide) 0 (OriginalProblems.Patterns.Matrix.neg (.le 0 0)) (by simp [OriginalProblems.Patterns.Matrix.inScope])
    (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero i))).mpr hsat
  exact not_lt_bot (hx0 0)

private theorem isSuccLimit_of_row1_lt {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α β : O} (hαβ : α < β) (h1 : rows 1 α β) : IsSuccLimit α := by
  have hpos : 0 < α := by
    by_contra h0
    have hα0 : α = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    subst hα0
    exact hαβ.ne (row1_refl_zero_eq hR h1).symm
  rw [Order.isSuccLimit_iff]
  refine ⟨fun hmin => hpos.ne' (le_antisymm (hmin (bot_le : (0 : O) ≤ α)) bot_le), ?_⟩
  intro γ hγα
  have hγlt : γ < α := hγα.lt
  have hγ1 : Order.succ γ ≤ α := Order.succ_le_of_lt hγlt
  have hαeq : α = Order.succ γ := le_antisymm (by
    by_contra hne
    have : Order.succ γ < α := lt_of_le_of_ne hγ1 (fun heq => hne heq.symm.le)
    exact hγα.2 (Order.lt_succ γ) this) hγ1
  have hiff := (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) α β).mp h1
  have hsat : sigma rows (fun x => x ≤ 2) false β (.le 0 1) [1] (fun _ => γ) :=
    ⟨fun _ => α, fun _ => hαβ, by simp [sigma, OriginalProblems.Patterns.Matrix.eval, not_le]; exact hγlt⟩
  obtain ⟨x, hxα, hxγ⟩ := (hiff.2 [1] (by decide) 1 (.le 0 1) (by simp [OriginalProblems.Patterns.Matrix.inScope])
    (fun _ => γ) (fun _ _ => hγlt)).mpr hsat
  simp only [sigma, OriginalProblems.Patterns.Matrix.eval, not_le] at hxγ
  exact not_lt.mpr (Order.le_of_lt_succ (hαeq ▸ hxα 0)) (by simpa using hxγ)

/-- Composition of `CoversFixed` maps fixing `X`. -/
private theorem coversFixed_comp {rows : Rows} {X Y Y' : Finset O} {h g : O → O}
    (hh : CoversFixed rows X Y h) (himg : Y.image h = Y')
    (hg : CoversFixed rows X Y' g) : CoversFixed rows X Y (g ∘ h) := by
  have hsub : (X ∪ Y).image h ⊆ X ∪ Y' := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_union.mp hw with hx | hy
    · rw [hh.2 w hx]; exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (himg ▸ Finset.mem_image_of_mem h hy)
  exact ⟨hh.1.comp (hg.1.mono_set hsub), fun x hx => by simp [hh.2 x hx, hg.2 x hx]⟩

/-- Always-true formula (inScope for any `m ≥ 1`). -/
private def pTop : OriginalProblems.Patterns.Matrix := .le 0 0

/-- Conjunction of a finite list of `OriginalProblems.Patterns.Matrix` formulas. -/
private def conjList : List OriginalProblems.Patterns.Matrix → OriginalProblems.Patterns.Matrix
  | [] => pTop
  | m :: ms => .conj m (conjList ms)

private theorem eval_conjList {rows : Rows} {ρ : ℕ → O} (ms : List OriginalProblems.Patterns.Matrix) :
    (conjList ms).eval rows (fun x => x ≤ 2) false ρ ↔
      ∀ q ∈ ms, q.eval rows (fun x => x ≤ 2) false ρ := by
  induction ms with
  | nil => simp [conjList, pTop, OriginalProblems.Patterns.Matrix.eval]
  | cons q qs ih =>
    simp only [conjList, OriginalProblems.Patterns.Matrix.eval, ih, List.mem_cons, forall_eq_or_imp]

private theorem inScope_conjList {m : ℕ} (hm : 0 < m) (ms : List OriginalProblems.Patterns.Matrix)
    (h : ∀ q ∈ ms, OriginalProblems.Patterns.Matrix.inScope m q) : OriginalProblems.Patterns.Matrix.inScope m (conjList ms) := by
  induction ms with
  | nil => exact ⟨hm, hm⟩
  | cons q qs ih => exact ⟨h q (by simp), ih fun r hr => h r (by simp [hr])⟩

/-- Encode `x_i < x_j`, `rows 1 x_i x_j`, `rows 2 x_i x_j` for `i, j < m`. -/
private noncomputable def diagramOf (rows : Rows) (m : ℕ) (env : ℕ → O) : OriginalProblems.Patterns.Matrix :=
  conjList <|
    ((List.finRange m).flatMap fun i =>
      (List.finRange m).flatMap fun j =>
        [if env i.1 < env j.1 then OriginalProblems.Patterns.Matrix.neg (.le j.1 i.1) else pTop,
         if rows 1 (env i.1) (env j.1) then OriginalProblems.Patterns.Matrix.row 1 i.1 j.1 else pTop,
         if rows 2 (env i.1) (env j.1) then OriginalProblems.Patterns.Matrix.row 2 i.1 j.1 else pTop])

private theorem diagramOf_inScope (rows : Rows) {m : ℕ} (hm : 0 < m) (env : ℕ → O) :
    OriginalProblems.Patterns.Matrix.inScope m (diagramOf rows m env) := by
  apply inScope_conjList hm
  intro q hq
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  obtain ⟨i, j, hq | hq | hq⟩ := hq
  · split_ifs at hq <;> subst hq <;> first | exact ⟨j.isLt, i.isLt⟩ | exact ⟨hm, hm⟩
  · split_ifs at hq <;> subst hq <;> first | exact ⟨i.isLt, j.isLt⟩ | exact ⟨hm, hm⟩
  · split_ifs at hq <;> subst hq <;> first | exact ⟨i.isLt, j.isLt⟩ | exact ⟨hm, hm⟩

private theorem diagramOf_self (rows : Rows) (m : ℕ) (env : ℕ → O) :
    (diagramOf rows m env).eval rows (fun x => x ≤ 2) false env := by
  rw [diagramOf, eval_conjList]
  intro q hq
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  obtain ⟨i, j, hq | hq | hq⟩ := hq
  · by_cases hlt : env i.1 < env j.1
    · simp only [if_pos hlt] at hq; subst hq
      simp only [OriginalProblems.Patterns.Matrix.eval]; exact not_le.mpr hlt
    · simp only [if_neg hlt] at hq; subst hq; simp [pTop, OriginalProblems.Patterns.Matrix.eval]
  · by_cases hr : rows 1 (env i.1) (env j.1)
    · simp only [if_pos hr] at hq; subst hq
      simp only [OriginalProblems.Patterns.Matrix.eval]; exact ⟨by decide, hr⟩
    · simp only [if_neg hr] at hq; subst hq; simp [pTop, OriginalProblems.Patterns.Matrix.eval]
  · by_cases hr : rows 2 (env i.1) (env j.1)
    · simp only [if_pos hr] at hq; subst hq
      simp only [OriginalProblems.Patterns.Matrix.eval]; exact ⟨by decide, hr⟩
    · simp only [if_neg hr] at hq; subst hq; simp [pTop, OriginalProblems.Patterns.Matrix.eval]

private theorem diagramOf_extract {rows : Rows} {m : ℕ} {env env' : ℕ → O}
    (h : (diagramOf rows m env).eval rows (fun x => x ≤ 2) false env') :
    (∀ i j : ℕ, i < m → j < m → env i < env j → env' i < env' j) ∧
    (∀ i j : ℕ, i < m → j < m → rows 1 (env i) (env j) → rows 1 (env' i) (env' j)) ∧
    (∀ i j : ℕ, i < m → j < m → rows 2 (env i) (env j) → rows 2 (env' i) (env' j)) := by
  rw [diagramOf, eval_conjList] at h
  refine ⟨fun i j hi hj hlt => ?_, fun i j hi hj hr => ?_, fun i j hi hj hr => ?_⟩
  · have hq := h (OriginalProblems.Patterns.Matrix.neg (.le j i)) (by
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
        or_false]
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, Or.inl (by simp [hlt])⟩)
    simp only [OriginalProblems.Patterns.Matrix.eval] at hq; exact not_le.mp hq
  · have hq := h (OriginalProblems.Patterns.Matrix.row 1 i j) (by
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
        or_false]
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, Or.inr (Or.inl (by simp [hr]))⟩)
    simp only [OriginalProblems.Patterns.Matrix.eval] at hq; exact hq.2
  · have hq := h (OriginalProblems.Patterns.Matrix.row 2 i j) (by
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
        or_false]
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, Or.inr (Or.inr (by simp [hr]))⟩)
    simp only [OriginalProblems.Patterns.Matrix.eval] at hq; exact hq.2

/-- Shift all variable indices in a `OriginalProblems.Patterns.Matrix` up by `1` to make room for an inner `∀ z` variable at `0`. -/
private def shiftVar : OriginalProblems.Patterns.Matrix → OriginalProblems.Patterns.Matrix
  | .eqn a b => .eqn (a + 1) (b + 1)
  | .le a b => .le (a + 1) (b + 1)
  | .row r a b => .row r (a + 1) (b + 1)
  | .add a b c => .add (a + 1) (b + 1) (c + 1)
  | .neg p => .neg (shiftVar p)
  | .conj p q => .conj (shiftVar p) (shiftVar q)

private theorem shiftVar_inScope {m : ℕ} {p : OriginalProblems.Patterns.Matrix} (hp : OriginalProblems.Patterns.Matrix.inScope m p) :
    OriginalProblems.Patterns.Matrix.inScope (m + 1) (shiftVar p) := by
  induction p with
  | eqn _ _ => exact ⟨Nat.succ_lt_succ hp.1, Nat.succ_lt_succ hp.2⟩
  | le _ _ => exact ⟨Nat.succ_lt_succ hp.1, Nat.succ_lt_succ hp.2⟩
  | row _ _ _ => exact ⟨Nat.succ_lt_succ hp.1, Nat.succ_lt_succ hp.2⟩
  | add _ _ _ => exact ⟨Nat.succ_lt_succ hp.1, Nat.succ_lt_succ hp.2.1, Nat.succ_lt_succ hp.2.2⟩
  | neg _ ih => exact ih hp
  | conj _ _ ihp ihq => exact ⟨ihp hp.1, ihq hp.2⟩

private theorem shiftVar_eval {rows : Rows} {p : OriginalProblems.Patterns.Matrix} (z : O) (ρ : ℕ → O) :
    (shiftVar p).eval rows (fun x => x ≤ 2) false
      (fun i => if i < 1 then z else ρ (i - 1)) ↔
    p.eval rows (fun x => x ≤ 2) false ρ := by
  induction p with
  | eqn _ _ => simp [shiftVar, OriginalProblems.Patterns.Matrix.eval]
  | le _ _ => simp [shiftVar, OriginalProblems.Patterns.Matrix.eval]
  | row _ _ _ => simp [shiftVar, OriginalProblems.Patterns.Matrix.eval]
  | add _ _ _ => simp [shiftVar, OriginalProblems.Patterns.Matrix.eval]
  | neg _ ih =>
    simp only [shiftVar, OriginalProblems.Patterns.Matrix.eval, not_iff_not]
    simpa [Nat.lt_one_iff] using ih
  | conj _ _ ihp ihq =>
    simp only [shiftVar, OriginalProblems.Patterns.Matrix.eval]
    exact and_congr (by simpa [Nat.lt_one_iff] using ihp) (by simpa [Nat.lt_one_iff] using ihq)

/-! ### Section 2: Lemma 3.2 (Equivalent `X`/`Y`-closed definitions & `presents` bridges) -/

/-- **Carlson (2016) Part I, Lemma 3.2(1) (`ρ = 1`)**:
Equivalence of the `X ∪ Y`-closed and separate `X`-closed / `Y`-closed covering definitions
of `≤₁` for `α < β`. (For `ρ = 1`, divisibility by `1` and closure of finite sets are trivial.) -/
theorem lemma_3_2_1 {rows : Rows} {α β : O} (_hαβ : α < β) :
    Rel1 rows α β ↔
      α ≤ β ∧ (1 : O) ∣ α ∧ ∀ (X Y : Finset O),
        IsClosed1 X → IsClosed1 Y →
        (∀ x ∈ X, x < α) → (∀ y ∈ Y, α ≤ y ∧ y < β) →
        ∃ h : O → O, CoversFixed rows X Y h ∧
          (∀ x ∈ X, ∀ y ∈ Y, x < h y) ∧ (∀ y ∈ Y, h y < α) := by
  constructor
  · rintro ⟨hle, h⟩
    exact ⟨hle, one_dvd α, fun X Y _ _ hX hY => h X Y hX hY⟩
  · rintro ⟨hle, _, h⟩
    exact ⟨hle, fun X Y hX hY => h X Y trivial trivial hX hY⟩

/-- **Carlson (2016) Part I, Lemma 3.2(2) (`ρ = 1`)**:
Equivalence of the `X ∪ Y`-closed and separate `X`-closed / `Y`-closed covering definitions
of `≤₂↓` for `α < β`. -/
theorem lemma_3_2_2 {rows : Rows} {α β : O} (_hαβ : α < β) :
    Rel2Down rows α β ↔
      α ≤ β ∧ (1 : O) ∣ α ∧ ∀ (X Y : Finset O),
        IsClosed1 X → IsClosed1 Y →
        (∀ x ∈ X, x < α) → (∀ y ∈ Y, α ≤ y ∧ y < β) →
        ∃ h : O → O, CoversFixed rows X Y h ∧
          (∀ x ∈ X, ∀ y ∈ Y, x < h y) ∧ (∀ y ∈ Y, h y < α) ∧
          (∀ y ∈ Y, rows 1 y β → rows 1 (h y) α) := by
  constructor
  · rintro ⟨hle, h⟩
    exact ⟨hle, one_dvd α, fun X Y _ _ hX hY => h X Y hX hY⟩
  · rintro ⟨hle, _, h⟩
    exact ⟨hle, fun X Y hX hY => h X Y trivial trivial hX hY⟩

/-- Forward bridge: `rows 1 α β` in `presents (· ≤ 2) false rows` implies `Rel1 rows α β`. -/
theorem rows1_imp_rel1 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α β : O} (h1 : rows 1 α β) : Rel1 rows α β := by
  have hiff := (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) α β).mp h1
  refine ⟨hiff.1, fun X Y hX hY => ?_⟩
  by_cases hYne : Y.Nonempty
  · let k := Y.card
    let n := X.card
    have hkpos : 0 < k := Finset.card_pos.mpr hYne
    let eY := Y.orderIsoOfFin rfl
    let eX := X.orderIsoOfFin rfl
    let w : Fin k → O := fun i => (eY i).1
    let v : ℕ → O := fun j => if hj : j < n then (eX ⟨j, hj⟩).1 else 0
    let envOf (u : Fin k → O) : ℕ → O := fun i => if hi : i < k then u ⟨i, hi⟩ else v (i - k)
    let env := envOf w
    have hdiag := diagramOf_self rows (k + n) env
    have hsat : sigma rows (fun x => x ≤ 2) false β (OriginalProblems.Patterns.Matrix.neg (diagramOf rows (k + n) env)) [k] v :=
      ⟨w, fun i => (hY (eY i).1 (eY i).2).2, by
        simp only [sigma, OriginalProblems.Patterns.Matrix.eval, not_not]
        exact hdiag⟩
    have hsc : OriginalProblems.Patterns.Matrix.inScope ([k].sum + n) (OriginalProblems.Patterns.Matrix.neg (diagramOf rows (k + n) env)) := by
      simpa [List.sum_singleton, OriginalProblems.Patterns.Matrix.inScope] using
        diagramOf_inScope rows (by omega : 0 < k + n) env
    obtain ⟨w', hw', hdiag'⟩ := (hiff.2 [k] (by simp) n (OriginalProblems.Patterns.Matrix.neg (diagramOf rows (k + n) env))
      hsc v (fun j hj => by simp [v, hj]; exact hX (eX ⟨j, hj⟩).1 (eX ⟨j, hj⟩).2)).mpr hsat
    simp only [sigma, OriginalProblems.Patterns.Matrix.eval, not_not] at hdiag'
    have ⟨hlt, hr1, hr2⟩ := diagramOf_extract (env := env) (env' := envOf w') hdiag'
    have hdisj : Disjoint X Y := Finset.disjoint_left.mpr fun x hx hy =>
      not_lt.mpr (hY x hy).1 (hX x hx)
    let h : O → O := fun z => if hz : z ∈ Y then w' (eY.symm ⟨z, hz⟩) else z
    have hh_X : ∀ x ∈ X, h x = x := fun x hx => dif_neg (Finset.disjoint_left.mp hdisj hx)
    have htoIdx : ∀ z ∈ X ∪ Y, ∃ i < k + n, env i = z ∧ envOf w' i = h z := by
      intro z hz
      rcases Finset.mem_union.mp hz with hx | hy
      · let j := eX.symm ⟨z, hx⟩
        have hj : j.1 < n := j.isLt
        have hnk : ¬(k + j.1 < k) := by omega
        refine ⟨k + j.1, by omega, ?_, ?_⟩
        · change (if _ : k + j.1 < k then _ else v (k + j.1 - k)) = z
          rw [dif_neg hnk, show k + j.1 - k = j.1 by omega]
          change (if _ : j.1 < n then (eX ⟨j.1, _⟩).1 else 0) = z
          rw [dif_pos hj]; exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hx⟩)
        · change (if _ : k + j.1 < k then _ else v (k + j.1 - k)) = h z
          rw [dif_neg hnk, show k + j.1 - k = j.1 by omega, hh_X z hx]
          change (if _ : j.1 < n then (eX ⟨j.1, _⟩).1 else 0) = z
          rw [dif_pos hj]; exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hx⟩)
      · let i := eY.symm ⟨z, hy⟩
        have hi : i.1 < k := i.isLt
        refine ⟨i.1, by omega, ?_, ?_⟩
        · change (if _ : i.1 < k then w ⟨i.1, _⟩ else _) = z
          rw [dif_pos hi]; exact congrArg Subtype.val (eY.apply_symm_apply ⟨z, hy⟩)
        · change (if _ : i.1 < k then w' ⟨i.1, _⟩ else _) = h z
          rw [dif_pos hi]; simp [h, dif_pos hy, i]
    refine ⟨h, ⟨⟨?_, ?_, ?_⟩, hh_X⟩, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨ia, hia, hae, hae'⟩ := htoIdx a ha
      obtain ⟨ib, hib, hbe, hbe'⟩ := htoIdx b hb
      rw [← hae', ← hbe']; exact hlt ia ib hia hib (by rwa [hae, hbe])
    · intro a ha b hb hab
      obtain ⟨ia, hia, hae, hae'⟩ := htoIdx a ha
      obtain ⟨ib, hib, hbe, hbe'⟩ := htoIdx b hb
      rw [← hae', ← hbe']; exact hr1 ia ib hia hib (by rwa [hae, hbe])
    · intro a ha b hb hab
      obtain ⟨ia, hia, hae, hae'⟩ := htoIdx a ha
      obtain ⟨ib, hib, hbe, hbe'⟩ := htoIdx b hb
      rw [← hae', ← hbe']; exact hr2 ia ib hia hib (by rwa [hae, hbe])
    · intro x hx y hy
      let j := eX.symm ⟨x, hx⟩
      let i := eY.symm ⟨y, hy⟩
      have hj : j.1 < n := j.isLt
      have hi : i.1 < k := i.isLt
      have hnk : ¬(k + j.1 < k) := by omega
      have h1_eq : env (k + j.1) = x := by
        change (if _ : k + j.1 < k then _ else v (k + j.1 - k)) = x
        rw [dif_neg hnk, show k + j.1 - k = j.1 by omega]
        change (if _ : j.1 < n then (eX ⟨j.1, _⟩).1 else 0) = x
        rw [dif_pos hj]; exact congrArg Subtype.val (eX.apply_symm_apply ⟨x, hx⟩)
      have h2_eq : env i.1 = y := by
        change (if _ : i.1 < k then w ⟨i.1, _⟩ else _) = y
        rw [dif_pos hi]; exact congrArg Subtype.val (eY.apply_symm_apply ⟨y, hy⟩)
      have h1'_eq : envOf w' (k + j.1) = x := by
        change (if _ : k + j.1 < k then _ else v (k + j.1 - k)) = x
        rw [dif_neg hnk, show k + j.1 - k = j.1 by omega]
        change (if _ : j.1 < n then (eX ⟨j.1, _⟩).1 else 0) = x
        rw [dif_pos hj]; exact congrArg Subtype.val (eX.apply_symm_apply ⟨x, hx⟩)
      have h2'_eq : envOf w' i.1 = h y := by
        change (if _ : i.1 < k then w' ⟨i.1, _⟩ else _) = h y
        rw [dif_pos hi]; simp [h, dif_pos hy, i]
      rw [← h1'_eq, ← h2'_eq]
      exact hlt (k + j.1) i.1 (by omega) (by omega) (by rw [h1_eq, h2_eq]; exact (hX x hx).trans_le (hY y hy).1)
    · intro y hy
      simpa [h, dif_pos hy] using hw' (eY.symm ⟨y, hy⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hYne; subst hYne
    exact ⟨id, ⟨isCovering_id rows _, fun _ _ => rfl⟩,
      fun _ _ _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- Forward bridge: `rows 2 α β` in `presents (· ≤ 2) false rows` implies `Rel2Down rows α β`. -/
theorem rows2_imp_rel2Down {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α β : O} (h2 : rows 2 α β) : Rel2Down rows α β := by
  have hiff := (hR.2 2 (by decide : 0 < 2) (by decide : 2 ≤ 2) α β).mp h2
  by_cases hαeq : α = β
  · subst hαeq
    refine ⟨le_rfl, fun _ Y _ hY => ?_⟩
    have hYempty : Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
      not_lt.mpr (hY y hy).1 (hY y hy).2
    subst hYempty
    exact ⟨id, ⟨isCovering_id rows _, fun _ _ => rfl⟩,
      fun _ _ _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hαβ : α < β := lt_of_le_of_ne hiff.1 hαeq
  have h1αβ : rows 1 α β := rows2_rows1 hR h2
  have hα_lim : IsSuccLimit α := isSuccLimit_of_row1_lt hR hαβ h1αβ
  refine ⟨hiff.1, fun X Y hX hY => ?_⟩
  by_cases hYne : Y.Nonempty
  · let k := Y.card
    let n := X.card
    have hkpos : 0 < k := Finset.card_pos.mpr hYne
    let eY := Y.orderIsoOfFin rfl
    let eX := X.orderIsoOfFin rfl
    let w : Fin k → O := fun i => (eY i).1
    let v : ℕ → O := fun j => if hj : j < n then (eX ⟨j, hj⟩).1 else 0
    let envOf (u : Fin k → O) : ℕ → O := fun i => if hi : i < k then u ⟨i, hi⟩ else v (i - k)
    let env := envOf w
    let row1Conds : List OriginalProblems.Patterns.Matrix := (List.finRange k).map fun i =>
      if rows 1 (w i) β then
        OriginalProblems.Patterns.Matrix.neg (.conj (.le (i.1 + 1) 0) (OriginalProblems.Patterns.Matrix.neg (.row 1 (i.1 + 1) 0)))
      else pTop
    let good : OriginalProblems.Patterns.Matrix := .conj (shiftVar (diagramOf rows (k + n) env)) (conjList row1Conds)
    let p : OriginalProblems.Patterns.Matrix := good
    have hsc : OriginalProblems.Patterns.Matrix.inScope ([k, 1].sum + n) p := by
      have hlen : [k, 1].sum + n = k + n + 1 := by simp [List.sum_cons]; omega
      rw [hlen]
      refine ⟨shiftVar_inScope (diagramOf_inScope rows (by omega : 0 < k + n) env), ?_⟩
      apply inScope_conjList (by omega : 0 < k + n + 1)
      intro q hq
      simp only [row1Conds, List.mem_map, List.mem_finRange, true_and] at hq
      obtain ⟨i, rfl⟩ := hq
      split_ifs
      · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · exact ⟨by omega, by omega⟩
    have hsat : sigma rows (fun x => x ≤ 2) false β p [k, 1] v := by
      refine ⟨w, fun i => (hY (eY i).1 (eY i).2).2, ?_⟩
      rintro ⟨z, hz, hnotgood⟩
      apply hnotgood
      have hgood_z : good.eval rows (fun x => x ≤ 2) false
          (fun idx => if idx < 1 then z 0 else env (idx - 1)) := by
        refine ⟨(shiftVar_eval (z 0) env).mpr (diagramOf_self rows (k + n) env), ?_⟩
        rw [eval_conjList]
        intro q hq
        simp only [row1Conds, List.mem_map, List.mem_finRange, true_and] at hq
        obtain ⟨i, rfl⟩ := hq
        by_cases h1i : rows 1 (w i) β
        · simp only [if_pos h1i, OriginalProblems.Patterns.Matrix.eval]
          rintro ⟨hle, hnr⟩
          have hle' : w i ≤ z 0 := by simpa [env, envOf, i.isLt] using hle
          exact hnr ⟨by decide, by
            simpa [env, envOf, i.isLt] using (laws hR).between h1i hle' (le_of_lt (hz 0))⟩
        · simp only [if_neg h1i, pTop, OriginalProblems.Patterns.Matrix.eval, le_rfl]
      have hfun_eq : (fun i => if h : i < 1 then z ⟨i, h⟩ else if h : i - 1 < k then w ⟨i - 1, h⟩ else v (i - 1 - k)) =
          (fun idx => if idx < 1 then z 0 else env (idx - 1)) := by
        funext idx; by_cases h : idx < 1
        · simp only [dif_pos h, if_pos h]; congr 1; exact Fin.ext (by omega)
        · simp only [dif_neg h, if_neg h, env, envOf]
      simp only [sigma, p]
      have := hgood_z
      rwa [← hfun_eq] at this
    obtain ⟨w', hw', hwall⟩ := (hiff.2 [k, 1] (by simp) n p hsc v
      (fun j hj => by simp [v, hj]; exact hX (eX ⟨j, hj⟩).1 (eX ⟨j, hj⟩).2)).mpr hsat
    have hgood_all : ∀ z < α,
        (diagramOf rows (k + n) env).eval rows (fun x => x ≤ 2) false (envOf w') ∧
        ∀ i : Fin k, rows 1 (w i) β → w' i ≤ z → rows 1 (w' i) z := by
      intro z hz
      have hgz : good.eval rows (fun x => x ≤ 2) false
          (fun idx => if idx < 1 then z else envOf w' (idx - 1)) := by
        by_contra hng
        apply hwall
        refine ⟨fun _ => z, fun _ => hz, ?_⟩
        have hfun_eq : (fun i => if h : i < 1 then z else if h : i - 1 < k then w' ⟨i - 1, h⟩ else v (i - 1 - k)) =
            (fun idx => if idx < 1 then z else envOf w' (idx - 1)) := by
          funext idx; by_cases h : idx < 1
          · simp [h]
          · simp [h, envOf]
        simp only [sigma, p]
        rwa [hfun_eq]
      refine ⟨(shiftVar_eval z (envOf w')).mp hgz.1, fun i h1i hle => ?_⟩
      have hq := (eval_conjList row1Conds).mp hgz.2
        (if rows 1 (w i) β then
          OriginalProblems.Patterns.Matrix.neg (.conj (.le (i.1 + 1) 0) (OriginalProblems.Patterns.Matrix.neg (.row 1 (i.1 + 1) 0))) else pTop)
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      simp only [if_pos h1i, OriginalProblems.Patterns.Matrix.eval] at hq
      by_contra hnr
      apply hq
      refine ⟨by simpa [envOf, i.isLt] using hle, fun hp => hnr (by simpa [envOf, i.isLt] using hp.2)⟩
    have hdiag' := (hgood_all 0 hα_lim.bot_lt).1
    have ⟨hlt, hr1, hr2⟩ := diagramOf_extract (env := env) (env' := envOf w') hdiag'
    have hdisj : Disjoint X Y := Finset.disjoint_left.mpr fun x hx hy =>
      not_lt.mpr (hY x hy).1 (hX x hx)
    let h : O → O := fun z => if hz : z ∈ Y then w' (eY.symm ⟨z, hz⟩) else z
    have hh_X : ∀ x ∈ X, h x = x := fun x hx => dif_neg (Finset.disjoint_left.mp hdisj hx)
    have htoIdx : ∀ z ∈ X ∪ Y, ∃ i < k + n, env i = z ∧ envOf w' i = h z := by
      intro z hz
      rcases Finset.mem_union.mp hz with hx | hy
      · let j := eX.symm ⟨z, hx⟩
        have hj : j.1 < n := j.isLt
        have hnk : ¬(k + j.1 < k) := by omega
        refine ⟨k + j.1, by omega, ?_, ?_⟩
        · change (if _ : k + j.1 < k then _ else v (k + j.1 - k)) = z
          rw [dif_neg hnk, show k + j.1 - k = j.1 by omega]
          change (if _ : j.1 < n then (eX ⟨j.1, _⟩).1 else 0) = z
          rw [dif_pos hj]; exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hx⟩)
        · change (if _ : k + j.1 < k then _ else v (k + j.1 - k)) = h z
          rw [dif_neg hnk, show k + j.1 - k = j.1 by omega, hh_X z hx]
          change (if _ : j.1 < n then (eX ⟨j.1, _⟩).1 else 0) = z
          rw [dif_pos hj]; exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hx⟩)
      · let i := eY.symm ⟨z, hy⟩
        have hi : i.1 < k := i.isLt
        refine ⟨i.1, by omega, ?_, ?_⟩
        · change (if _ : i.1 < k then w ⟨i.1, _⟩ else _) = z
          rw [dif_pos hi]; exact congrArg Subtype.val (eY.apply_symm_apply ⟨z, hy⟩)
        · change (if _ : i.1 < k then w' ⟨i.1, _⟩ else _) = h z
          rw [dif_pos hi]; simp [h, dif_pos hy, i]
    have hrow_pres : ∀ y ∈ Y, rows 1 y β → rows 1 (h y) α := by
      intro y hy hr1y
      let i := eY.symm ⟨y, hy⟩
      have hwi : w i = y := by simp [w, i]
      have hhwi : h y = w' i := by simp [h, dif_pos hy, i]
      rw [hhwi]
      refine (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) (w' i) α).mpr ⟨le_of_lt (hw' i), ?_⟩
      intro blocks hbl n' q hqsc v' hv'
      cases blocks with
      | nil => exact Iff.rfl
      | cons m bs =>
        have hbs : bs = [] := by cases bs with | nil => rfl | cons _ _ => simp at hbl
        subst hbs
        constructor
        · rintro ⟨t, ht, hholds⟩
          exact ⟨t, fun idx => lt_trans (ht idx) (hw' i), hholds⟩
        · rintro ⟨t, ht, hholds⟩
          let s : Finset O := insert (w' i) (Finset.univ.image (fun idx : Fin m => Order.succ (t idx)))
          let z : O := s.sup' (Finset.insert_nonempty _ _) id
          have hz_le : w' i ≤ z := Finset.le_sup' id (Finset.mem_insert_self _ _)
          have hz_lt : z < α := by
            rw [Finset.sup'_lt_iff]
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | himg
            · exact hw' i
            · rcases Finset.mem_image.mp himg with ⟨idx, _, rfl⟩
              exact hα_lim.succ_lt (ht idx)
          have ht_lt : ∀ idx : Fin m, t idx < z := fun idx =>
            lt_of_lt_of_le (Order.lt_succ (t idx))
              (Finset.le_sup' (f := id)
                (Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem (fun idx : Fin m => Order.succ (t idx)) (Finset.mem_univ idx))))
          have h1z : rows 1 (w' i) z := (hgood_all z hz_lt).2 i (hwi ▸ hr1y) hz_le
          have hiffz := (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) (w' i) z).mp h1z
          exact (hiffz.2 [m] (by simp) n' q hqsc v' hv').mpr ⟨t, ht_lt, hholds⟩
    refine ⟨h, ⟨⟨?_, ?_, ?_⟩, hh_X⟩, ?_, ?_, hrow_pres⟩
    · intro a ha b hb hab
      obtain ⟨ia, hia, hae, hae'⟩ := htoIdx a ha; obtain ⟨ib, hib, hbe, hbe'⟩ := htoIdx b hb
      rw [← hae', ← hbe']; exact hlt ia ib hia hib (by rwa [hae, hbe])
    · intro a ha b hb hab
      obtain ⟨ia, hia, hae, hae'⟩ := htoIdx a ha; obtain ⟨ib, hib, hbe, hbe'⟩ := htoIdx b hb
      rw [← hae', ← hbe']; exact hr1 ia ib hia hib (by rwa [hae, hbe])
    · intro a ha b hb hab
      obtain ⟨ia, hia, hae, hae'⟩ := htoIdx a ha; obtain ⟨ib, hib, hbe, hbe'⟩ := htoIdx b hb
      rw [← hae', ← hbe']; exact hr2 ia ib hia hib (by rwa [hae, hbe])
    · intro x hx y hy
      let j := eX.symm ⟨x, hx⟩
      let i := eY.symm ⟨y, hy⟩
      have hj : j.1 < n := j.isLt
      have hi : i.1 < k := i.isLt
      have hnk : ¬(k + j.1 < k) := by omega
      have h1_eq : env (k + j.1) = x := by
        change (if _ : k + j.1 < k then _ else v (k + j.1 - k)) = x
        rw [dif_neg hnk, show k + j.1 - k = j.1 by omega]
        change (if _ : j.1 < n then (eX ⟨j.1, _⟩).1 else 0) = x
        rw [dif_pos hj]; exact congrArg Subtype.val (eX.apply_symm_apply ⟨x, hx⟩)
      have h2_eq : env i.1 = y := by
        change (if _ : i.1 < k then w ⟨i.1, _⟩ else _) = y
        rw [dif_pos hi]; exact congrArg Subtype.val (eY.apply_symm_apply ⟨y, hy⟩)
      have h1'_eq : envOf w' (k + j.1) = x := by
        change (if _ : k + j.1 < k then _ else v (k + j.1 - k)) = x
        rw [dif_neg hnk, show k + j.1 - k = j.1 by omega]
        change (if _ : j.1 < n then (eX ⟨j.1, _⟩).1 else 0) = x
        rw [dif_pos hj]; exact congrArg Subtype.val (eX.apply_symm_apply ⟨x, hx⟩)
      have h2'_eq : envOf w' i.1 = h y := by
        change (if _ : i.1 < k then w' ⟨i.1, _⟩ else _) = h y
        rw [dif_pos hi]; simp [h, dif_pos hy, i]
      rw [← h1'_eq, ← h2'_eq]
      exact hlt (k + j.1) i.1 (by omega) (by omega) (by rw [h1_eq, h2_eq]; exact (hX x hx).trans_le (hY y hy).1)
    · intro y hy; simpa [h, dif_pos hy] using hw' (eY.symm ⟨y, hy⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hYne; subst hYne
    exact ⟨id, ⟨isCovering_id rows _, fun _ _ => rfl⟩,
      fun _ _ _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩

/-! ### Section 3: Lemma 3.5(1) (Cofinal covering pullbacks for `≤₁`) -/

/-- **Carlson (2016) Part I, Lemma 3.5(1) (`ρ = 1`)**:
If `Rel1 rows α β`, `X ⊆ α`, and `Y ⊆ [α, β)` are finite, then there are cofinally many `Ỹ ⊆ α`
such that `X ∪ Ỹ` covers `X ∪ Y` (fixing `X`). -/
theorem lemma_3_5_1 {rows : Rows} {α β : O} (h1 : Rel1 rows α β)
    {X Y : Finset O}
    (hX : ∀ x ∈ X, x < α) (hY : ∀ y ∈ Y, α ≤ y ∧ y < β) :
    ∀ u < α, ∃ h : O → O, CoversFixed rows X Y h ∧
      (∀ y ∈ Y, u < h y ∧ h y < α) := by
  intro u hu
  have hX' : ∀ x ∈ insert u X, x < α := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu
    · exact hX x hx'
  obtain ⟨h, ⟨hcov, hfix⟩, hgt, hlt⟩ := h1.2 (insert u X) Y hX' hY
  have hsub : X ∪ Y ⊆ insert u X ∪ Y :=
    Finset.union_subset_union_left (Finset.subset_insert u X)
  exact ⟨h, ⟨hcov.mono_set hsub, fun x hx => hfix x (Finset.mem_insert_of_mem hx)⟩,
    fun y hy => ⟨hgt u (Finset.mem_insert_self u X) y hy, hlt y hy⟩⟩

/-- Direct `presents (· ≤ 2) false rows` version of Lemma 3.5(1). -/
theorem lemma_3_5_1_rows {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α β : O} (h1 : rows 1 α β) {X Y : Finset O}
    (hX : ∀ x ∈ X, x < α) (hY : ∀ y ∈ Y, α ≤ y ∧ y < β) :
    ∀ u < α, ∃ h : O → O, CoversFixed rows X Y h ∧
      (∀ y ∈ Y, u < h y ∧ h y < α) :=
  lemma_3_5_1 (rows1_imp_rel1 hR h1) hX hY

/-! ### Section 4: Lemma 3.6(2) (Cofinal `<₂`-successors for `α <₂ β <₂ γ`) -/

/-- **Carlson (2016) Part I, Lemma 3.6(2) (`ρ = 1`)**:
If `α <₂ β <₂ γ` in a pure-`R₂` presentation, then the collection of ordinals `δ` with
`α <₂ δ` is cofinal in `γ`. -/
theorem lemma_3_6_2 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α β γ : O} (hαβ : α < β) (h2αβ : rows 2 α β)
    (hβγ : β < γ) (h2βγ : rows 2 β γ) :
    ∀ u < γ, ∃ δ, u < δ ∧ δ < γ ∧ α < δ ∧ rows 2 α δ := by
  have h1βγ : rows 1 β γ := rows2_rows1 hR h2βγ
  have hiff1 := (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) β γ).mp h1βγ
  have hiff2 := (hR.2 2 (by decide : 0 < 2) (by decide : 2 ≤ 2) β γ).mp h2βγ
  have hcof_β : ∀ u < β, ∃ δ, u < δ ∧ δ < β ∧ α < δ ∧ rows 2 α δ := by
    intro u hu
    let m : O := max u α
    have hm : m < β := max_lt hu hαβ
    let q : OriginalProblems.Patterns.Matrix := OriginalProblems.Patterns.Matrix.neg (.conj (OriginalProblems.Patterns.Matrix.neg (.le 0 1)) (.row 2 2 0))
    have hsc : OriginalProblems.Patterns.Matrix.inScope ([1].sum + 2) q := by simp [q, OriginalProblems.Patterns.Matrix.inScope]
    let v : ℕ → O := fun i => if i = 0 then m else α
    have hv : ∀ i < 2, v i < β := fun i _ => by
      by_cases hi : i = 0
      · simpa [v, hi] using hm
      · simpa [v, hi] using hαβ
    have hsat : sigma rows (fun x => x ≤ 2) false γ q [1] v :=
      ⟨fun _ => β, fun _ => hβγ, by
        simp [sigma, q, OriginalProblems.Patterns.Matrix.eval, v, not_le, h2αβ, hm]⟩
    obtain ⟨w, hw, hholds⟩ := (hiff1.2 [1] (by simp) 2 q hsc v hv).mpr hsat
    simp only [sigma, q, OriginalProblems.Patterns.Matrix.eval, not_not, v, not_le] at hholds
    have hm_lt : m < w 0 := hholds.1
    exact ⟨w 0, (le_max_left u α).trans_lt hm_lt, hw 0, (le_max_right u α).trans_lt hm_lt, hholds.2.2⟩
  intro u hu
  by_contra hnone
  push Not at hnone
  let p : OriginalProblems.Patterns.Matrix := OriginalProblems.Patterns.Matrix.neg (.conj (OriginalProblems.Patterns.Matrix.neg (.le 0 1)) (.conj (OriginalProblems.Patterns.Matrix.neg (.le 0 2)) (.row 2 2 0)))
  have hsc2 : OriginalProblems.Patterns.Matrix.inScope ([1, 1].sum + 1) p := by simp [p, OriginalProblems.Patterns.Matrix.inScope]
  have hsat2 : sigma rows (fun x => x ≤ 2) false γ p [1, 1] (fun _ => α) := by
    refine ⟨fun _ => u, fun _ => hu, ?_⟩
    rintro ⟨δ, hδγ, hnot⟩
    apply hnot
    simp only [sigma, p, OriginalProblems.Patterns.Matrix.eval, not_le]
    rintro ⟨huδ, hαδ, h2δ⟩
    have huδ' : u < δ 0 := by simpa using huδ
    have hαδ' : α < δ 0 := by simpa using hαδ
    have h2δ' : rows 2 α (δ 0) := by simpa using h2δ.2
    exact hnone (δ 0) huδ' (hδγ 0) hαδ' h2δ'
  obtain ⟨u', hu', hnot2⟩ := (hiff2.2 [1, 1] (by decide) 1 p hsc2 (fun _ => α)
    (fun _ _ => hαβ)).mpr hsat2
  obtain ⟨δ, huδ, hδβ, hαδ, h2δ⟩ := hcof_β (u' 0) (hu' 0)
  apply hnot2
  refine ⟨fun _ => δ, fun _ => hδβ, ?_⟩
  simp only [sigma, p, OriginalProblems.Patterns.Matrix.eval, not_le]
  intro h
  exact h ⟨by simpa using huδ, by simpa using hαδ, ⟨by decide, by simpa using h2δ⟩⟩

/-! ### Section 5: Lemma 3.7(2) (`≤₂` respects `≤₁`) -/

/-- **Carlson (2016) Part I, Lemma 3.7(2) (`ρ = 1`)**:
If `α ≤₁ β ≤₁ γ` and `α ≤₂ γ`, then `α ≤₂ β`.
*(Note on Carlson's printed proof p. 14: it writes "`(Ỹ)ᵢ ≤₁ α` whenever `(Ỹ)ᵢ ≤₁ β`";
the intended condition is "`(Ỹ)ᵢ ≤₁ α` whenever `(Y)ᵢ ≤₁ β`", using transitivity of `≤₁`.)* -/
theorem lemma_3_7_2 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α β γ : O} (h1αβ : rows 1 α β) (h1βγ : rows 1 β γ)
    (h2αγ : Rel2 rows α γ) : Rel2 rows α β := by
  by_cases hβγ : β = γ
  · rwa [hβγ]
  have hβltγ : β < γ := lt_of_le_of_ne ((laws hR).le h1βγ) hβγ
  constructor
  · refine ⟨(laws hR).le h1αβ, fun X Y hX hY => ?_⟩
    have hYγ : ∀ y ∈ Y, α ≤ y ∧ y < γ := fun y hy =>
      ⟨(hY y hy).1, (hY y hy).2.trans_le ((laws hR).le h1βγ)⟩
    obtain ⟨h, hfix, hgt, hlt, hrow⟩ := h2αγ.1.2 X Y hX hYγ
    exact ⟨h, hfix, hgt, hlt, fun y hy hr1 => hrow y hy ((laws hR).trans hr1 h1βγ)⟩
  · refine ⟨(laws hR).le h1αβ, fun X Y hX hY hXY hcof u hu => ?_⟩
    obtain ⟨Y', hY'bd, hcov'⟩ := h2αγ.2.2 X Y hX hY hXY hcof β hβltγ
    have hY'in : ∀ y' ∈ Y', β ≤ y' ∧ y' < γ := fun y' hy' => ⟨(hY'bd y' hy').1.le, (hY'bd y' hy').2⟩
    have hXβ : ∀ x ∈ X, x < β := fun x hx => (hX x hx).trans_le ((laws hR).le h1αβ)
    obtain ⟨g, hgfix, hglt⟩ := lemma_3_5_1_rows hR h1βγ hXβ hY'in u hu
    obtain ⟨h, hhfix, hhimg⟩ := hcov'
    refine ⟨Y'.image g, fun z hz => ?_, ⟨g ∘ h, coversFixed_comp hhfix hhimg hgfix, by
      rw [← Finset.image_image, hhimg]⟩⟩
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hz
    exact hglt y' hy'

/-! ### Section 6: Lemma 3.7(4) (`Rel2Down` is a partial order) -/

/-- **Carlson (2016) Part I, Lemma 3.7(4) (`ρ = 1`)**: `Rel2Down rows` is a partial order on `Ord`
(with `presents (· ≤ 2) false rows` for `rows 1` interval closure in transitivity). -/
theorem lemma_3_7_4_rel2Down {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    IsPartialOrder O (Rel2Down rows) where
  refl α := ⟨le_rfl, fun _ Y _ hY => by
    have hYempty : Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
      not_lt.mpr (hY y hy).1 (hY y hy).2
    subst hYempty
    exact ⟨id, ⟨isCovering_id rows _, fun _ _ => rfl⟩,
      fun _ _ _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  trans α β γ hαβ hβγ := by
    by_cases heq : α = β
    · rwa [heq]
    have hαltβ : α < β := lt_of_le_of_ne hαβ.1 heq
    refine ⟨hαβ.1.trans hβγ.1, fun X Y hX hY => ?_⟩
    let Y' : Finset O := insert α Y
    have hY'bd : ∀ y ∈ Y', α ≤ y ∧ y < γ := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact ⟨le_rfl, hαltβ.trans_le hβγ.1⟩
      · exact hY y hy'
    let Y_lo : Finset O := Y'.filter (· < β)
    let Y_hi : Finset O := Y'.filter (fun y => β ≤ y)
    have hα_mem_lo : α ∈ Y_lo := Finset.mem_filter.mpr ⟨Finset.mem_insert_self α Y, hαltβ⟩
    have hXlo : ∀ x ∈ X ∪ Y_lo, x < β := fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hy
      · exact (hX x hx).trans hαltβ
      · exact (Finset.mem_filter.mp hy).2
    have hYhi : ∀ y ∈ Y_hi, β ≤ y ∧ y < γ := fun y hy =>
      ⟨(Finset.mem_filter.mp hy).2, (hY'bd y (Finset.mem_filter.mp hy).1).2⟩
    obtain ⟨g, ⟨hgcov, hgfix⟩, hggt, hglt, hgrow⟩ := hβγ.2 (X ∪ Y_lo) Y_hi hXlo hYhi
    let Ystar : Finset O := Y_lo ∪ Y_hi.image g
    have hYstar_bd : ∀ z ∈ Ystar, α ≤ z ∧ z < β := fun z hz => by
      rcases Finset.mem_union.mp hz with hlo | himg
      · exact ⟨(hY'bd z (Finset.mem_filter.mp hlo).1).1, (Finset.mem_filter.mp hlo).2⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp himg
        exact ⟨(hggt α (Finset.mem_union_right _ hα_mem_lo) y hy).le, hglt y hy⟩
    have hg_Y'_img : Y'.image g = Ystar := by
      ext z; simp only [Finset.mem_image, Ystar, Finset.mem_union]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hlt : y < β
        · left
          have hylo : y ∈ Y_lo := Finset.mem_filter.mpr ⟨hy, hlt⟩
          rwa [hgfix y (Finset.mem_union_right _ hylo)]
        · right
          exact ⟨y, Finset.mem_filter.mpr ⟨hy, not_lt.mp hlt⟩, rfl⟩
      · rintro (hlo | ⟨y, hy, rfl⟩)
        · exact ⟨z, (Finset.mem_filter.mp hlo).1, hgfix z (Finset.mem_union_right _ hlo)⟩
        · exact ⟨y, (Finset.mem_filter.mp hy).1, rfl⟩
    have hgfix_X : CoversFixed rows X Y' g := by
      refine ⟨hgcov.mono_set (by
        intro z hz
        rcases Finset.mem_union.mp hz with hx | hy
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · by_cases hlt : z < β
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hlt⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, not_lt.mp hlt⟩)),
        fun x hx => hgfix x (Finset.mem_union_left _ hx)⟩
    obtain ⟨f, hffix, hfgt, hflt, hfrow⟩ := hαβ.2 X Ystar hX hYstar_bd
    have hcomp : CoversFixed rows X Y' (f ∘ g) := coversFixed_comp hgfix_X hg_Y'_img hffix
    have hsub : X ∪ Y ⊆ X ∪ Y' := Finset.union_subset_union_right (Finset.subset_insert α Y)
    refine ⟨f ∘ g, ⟨hcomp.1.mono_set hsub, hcomp.2⟩, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact hfgt x hx (g y) (hg_Y'_img ▸ Finset.mem_image_of_mem g (Finset.mem_insert_of_mem hy))
    · intro y hy
      exact hflt (g y) (hg_Y'_img ▸ Finset.mem_image_of_mem g (Finset.mem_insert_of_mem hy))
    · intro y hy hr1
      have hy' : y ∈ Y' := Finset.mem_insert_of_mem hy
      have hgy_mem : g y ∈ Ystar := hg_Y'_img ▸ Finset.mem_image_of_mem g hy'
      refine hfrow (g y) hgy_mem ?_
      by_cases hlt : y < β
      · have hylo : y ∈ Y_lo := Finset.mem_filter.mpr ⟨hy', hlt⟩
        rw [hgfix y (Finset.mem_union_right _ hylo)]
        exact (laws hR).between hr1 hlt.le hβγ.1
      · exact hgrow y (Finset.mem_filter.mpr ⟨hy', not_lt.mp hlt⟩) hr1
  antisymm _ _ h1 h2 := le_antisymm h1.1 h2.1

/-! ### Section 7: Lemma 3.8(1) (Diagonal limit closure) -/

private theorem finset_sup_lt {S : Finset O} {b : O} (hb : 0 < b) (h : ∀ x ∈ S, x < b) :
    (if hne : S.Nonempty then S.sup' hne id else 0) < b := by
  split_ifs with hne
  · exact (Finset.sup'_lt_iff hne).mpr h
  · exact hb

private theorem finset_le_sup_of_mem {S : Finset O} {x : O} (hx : x ∈ S) :
    x ≤ (if hne : S.Nonempty then S.sup' hne id else 0) := by
  rw [dif_pos ⟨x, hx⟩]
  exact Finset.le_sup' id hx

/-- **Carlson (2016) Part I, Lemma 3.8(1) (`Rel1`)**:
For `0 < α < β`, if for all `α' < α` and `β' < β` there exist `α'' ∈ (α', α]` and `β'' ∈ (β', β]`
with `Rel1 rows α'' β''`, then `Rel1 rows α β`. -/
theorem lemma_3_8_1_rel1 {rows : Rows} {α β : O}
    (hα0 : 0 < α) (hαβ : α < β)
    (hdiag : ∀ α' < α, ∀ β' < β,
      ∃ α'' β'', α' < α'' ∧ α'' ≤ α ∧ β' < β'' ∧ β'' ≤ β ∧ Rel1 rows α'' β'') :
    Rel1 rows α β := by
  refine ⟨hαβ.le, fun X Y hX hY => ?_⟩
  let α' : O := if hne : X.Nonempty then X.sup' hne id else 0
  have hα'lt : α' < α := finset_sup_lt hα0 hX
  let β' : O := max α (if hne : Y.Nonempty then Y.sup' hne id else 0)
  have hβ'lt : β' < β := max_lt hαβ (finset_sup_lt (hα0.trans hαβ) fun y hy => (hY y hy).2)
  obtain ⟨α'', β'', hα'α'', hα''α, hβ'β'', _, hr1⟩ := hdiag α' hα'lt β' hβ'lt
  have hX'' : ∀ x ∈ X, x < α'' := fun x hx => (finset_le_sup_of_mem hx).trans_lt hα'α''
  have hY'' : ∀ y ∈ Y, α'' ≤ y ∧ y < β'' := fun y hy =>
    ⟨hα''α.trans (hY y hy).1,
     lt_of_le_of_lt (le_trans (finset_le_sup_of_mem hy) (le_max_right _ _)) hβ'β''⟩
  obtain ⟨h, hfix, hgt, hlt⟩ := hr1.2 X Y hX'' hY''
  exact ⟨h, hfix, hgt, fun y hy => (hlt y hy).trans_le hα''α⟩

/-- **Carlson (2016) Part I, Lemma 3.8(1) (`Rel2`, full `k = 2` clause)**:
For `0 < α < β`, if for all `α' < α` and `β' < β` there exist `α'' ∈ (α', α]` and `β'' ∈ (β', β]`
with `rows 2 α'' β''` and `Rel2 rows α'' β''`, then `Rel2 rows α β`. -/
theorem lemma_3_8_1_rel2 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α β : O} (hα0 : 0 < α) (hαβ : α < β)
    (hdiag : ∀ α' < α, ∀ β' < β,
      ∃ α'' β'', α' < α'' ∧ α'' ≤ α ∧ β' < β'' ∧ β'' ≤ β ∧
        rows 2 α'' β'' ∧ Rel2 rows α'' β'') :
    Rel2 rows α β := by
  constructor
  · refine ⟨hαβ.le, fun X Y hX hY => ?_⟩
    let α' : O := if hne : X.Nonempty then X.sup' hne id else 0
    have hα'lt : α' < α := finset_sup_lt hα0 hX
    let β' : O := max α (if hne : Y.Nonempty then Y.sup' hne id else 0)
    have hβ'lt : β' < β := max_lt hαβ (finset_sup_lt (hα0.trans hαβ) fun y hy => (hY y hy).2)
    obtain ⟨α'', β'', hα'α'', hα''α, hβ'β'', hβ''β, hr2, hrel2⟩ := hdiag α' hα'lt β' hβ'lt
    have hX'' : ∀ x ∈ X, x < α'' := fun x hx => (finset_le_sup_of_mem hx).trans_lt hα'α''
    have hY'' : ∀ y ∈ Y, α'' ≤ y ∧ y < β'' := fun y hy =>
      ⟨hα''α.trans (hY y hy).1,
       lt_of_le_of_lt (le_trans (finset_le_sup_of_mem hy) (le_max_right _ _)) hβ'β''⟩
    obtain ⟨h, hfix, hgt, hlt, hrow⟩ := hrel2.1.2 X Y hX'' hY''
    have h1α''α : rows 1 α'' α :=
      (laws hR).between (rows2_rows1 hR hr2) hα''α ((le_max_left α _).trans_lt hβ'β'').le
    exact ⟨h, hfix, hgt, fun y hy => (hlt y hy).trans_le hα''α,
      fun y hy hr1y =>
        (laws hR).trans (hrow y hy ((laws hR).between hr1y (hY'' y hy).2.le hβ''β)) h1α''α⟩
  · refine ⟨hαβ.le, fun X Y hX hY hXY hcof u hu => ?_⟩
    let α' : O := max (if hne : X.Nonempty then X.sup' hne id else 0)
                      (if hne : Y.Nonempty then Y.sup' hne id else 0)
    have hα'lt : α' < α := max_lt (finset_sup_lt hα0 hX) (finset_sup_lt hα0 hY)
    obtain ⟨α'', β'', hα'α'', hα''α, huβ'', hβ''β, hr2, hrel2⟩ :=
      hdiag α' hα'lt (max α u) (max_lt hαβ hu)
    have hX'' : ∀ x ∈ X, x < α'' := fun x hx =>
      lt_of_le_of_lt (le_trans (finset_le_sup_of_mem hx) (le_max_left _ _)) hα'α''
    have hY'' : ∀ y ∈ Y, y < α'' := fun y hy =>
      lt_of_le_of_lt (le_trans (finset_le_sup_of_mem hy) (le_max_right _ _)) hα'α''
    have hα_lt_β'' : α < β'' := (le_max_left α u).trans_lt huβ''
    have hu_lt_β'' : u < β'' := (le_max_right α u).trans_lt huβ''
    have h1α''α : rows 1 α'' α :=
      (laws hR).between (rows2_rows1 hR hr2) hα''α hα_lt_β''.le
    have hcof'' : CofinalCovers rows X Y α'' := by
      intro w hw
      by_cases heq : α'' = α
      · simpa [heq] using hcof w (by rwa [heq] at hw)
      · have hlt_α : α'' < α := lt_of_le_of_ne hα''α heq
        obtain ⟨Y', hY'bd, h, hfix, himg⟩ := hcof α'' hlt_α
        have hY'in : ∀ y' ∈ Y', α'' ≤ y' ∧ y' < α := fun y' hy' => ⟨(hY'bd y' hy').1.le, (hY'bd y' hy').2⟩
        obtain ⟨g, hgfix, hglt⟩ := lemma_3_5_1_rows hR h1α''α hX'' hY'in w hw
        exact ⟨Y'.image g, fun z hz => by
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hz; exact hglt y' hy',
          ⟨g ∘ h, coversFixed_comp hfix himg hgfix, by rw [← Finset.image_image, himg]⟩⟩
    obtain ⟨Ytilde, hYtbd, hcovt⟩ := hrel2.2.2 X Y hX'' hY'' hXY hcof'' u hu_lt_β''
    exact ⟨Ytilde, fun z hz => ⟨(hYtbd z hz).1, (hYtbd z hz).2.trans_le hβ''β⟩, hcovt⟩

/-- **Carlson (2016) Part I, Lemma 3.8(1) (`rows 1` in `presents (· ≤ 2) false rows`)**:
For `0 < α < β`, if for all `α' < α` and `β' < β` there exist `α'' ∈ (α', α]` and `β'' ∈ (β', β]`
with `rows 1 α'' β''`, then `rows 1 α β`. -/
theorem lemma_3_8_1_rows1 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α β : O} (hα0 : 0 < α) (hαβ : α < β)
    (hdiag : ∀ α' < α, ∀ β' < β,
      ∃ α'' β'', α' < α'' ∧ α'' ≤ α ∧ β' < β'' ∧ β'' ≤ β ∧ rows 1 α'' β'') :
    rows 1 α β := by
  refine (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) α β).mpr ⟨hαβ.le, ?_⟩
  intro blocks hbl n q hqsc v hv
  cases blocks with
  | nil => exact Iff.rfl
  | cons k bs =>
    have hbs : bs = [] := by cases bs with | nil => rfl | cons _ _ => simp at hbl
    subst hbs
    constructor
    · rintro ⟨w, hw, hholds⟩
      exact ⟨w, fun i => lt_trans (hw i) hαβ, hholds⟩
    · rintro ⟨w, hw, hholds⟩
      let S_v : Finset O := (Finset.univ : Finset (Fin n)).image (fun i => v i.1)
      let S_w : Finset O := (Finset.univ : Finset (Fin k)).image w
      let α' : O := if hne : S_v.Nonempty then S_v.sup' hne id else 0
      have hα'lt : α' < α := finset_sup_lt hα0 fun x hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hv i.1 i.isLt
      let β' : O := max α (if hne : S_w.Nonempty then S_w.sup' hne id else 0)
      have hβ'lt : β' < β := max_lt hαβ (finset_sup_lt (hα0.trans hαβ) fun y hy => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hw i)
      obtain ⟨α'', β'', hα'α'', hα''α, hβ'β'', _, hr1⟩ := hdiag α' hα'lt β' hβ'lt
      have hiff := (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) α'' β'').mp hr1
      have hv'' : ∀ i < n, v i < α'' := fun i hi =>
        (finset_le_sup_of_mem (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)).trans_lt hα'α''
      have hw'' : ∀ i : Fin k, w i < β'' := fun i =>
        lt_of_le_of_lt (le_trans (finset_le_sup_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) (le_max_right _ _)) hβ'β''
      obtain ⟨w', hw', hholds'⟩ := (hiff.2 [k] (by simp) n q hqsc v hv'').mpr ⟨w, hw'', hholds⟩
      exact ⟨w', fun i => (hw' i).trans_le hα''α, hholds'⟩

/-! ### Section 8: `R1Calculator` `< ε₀` Verification (`by decide`) -/

section SubEps0Checks

private def noteZero : NONote := ⟨ONote.zero, by decide⟩
private def noteOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def noteTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def noteOmega : NONote := ⟨ONote.oadd noteOne.val 1 ONote.zero, by decide⟩
private def noteOmegaPlus1 : NONote := ⟨ONote.oadd noteOne.val 1 noteOne.val, by decide⟩
private def noteOmegaPlus2 : NONote := ⟨ONote.oadd noteOne.val 1 noteTwo.val, by decide⟩
private def noteOmegaSq : NONote := ⟨ONote.oadd noteTwo.val 1 ONote.zero, by decide⟩
private def noteOmegaSqPlus2 : NONote := ⟨ONote.oadd noteTwo.val 1 noteTwo.val, by decide⟩

theorem r1_endpoint_zero : endpoint noteZero.val = noteZero.val := by decide
theorem r1_endpoint_one : endpoint noteOne.val = noteOne.val := by decide
theorem r1_endpoint_omega : endpoint noteOmega.val = noteOmegaPlus1.val := by decide
theorem r1_interval_omega_omegaPlus1 : intervalCheck noteOmega noteOmegaPlus1 = true := by decide
theorem r1_interval_omega_omegaPlus2 : intervalCheck noteOmega noteOmegaPlus2 = false := by decide
theorem r1_endpoint_omegaSq : endpoint noteOmegaSq.val = noteOmegaSqPlus2.val := by decide
theorem r1_interval_omegaSq_omegaSqPlus2 : intervalCheck noteOmegaSq noteOmegaSqPlus2 = true := by decide

end SubEps0Checks

/-! ### Axiom Audit -/

#print axioms lemma_3_2_1
#print axioms lemma_3_2_2
#print axioms rows1_imp_rel1
#print axioms rows2_imp_rel2Down
#print axioms lemma_3_5_1
#print axioms lemma_3_5_1_rows
#print axioms lemma_3_6_2
#print axioms lemma_3_7_2
#print axioms lemma_3_7_4_rel2Down
#print axioms lemma_3_8_1_rel1
#print axioms lemma_3_8_1_rel2
#print axioms lemma_3_8_1_rows1
#print axioms r1_endpoint_zero
#print axioms r1_endpoint_one
#print axioms r1_endpoint_omega
#print axioms r1_interval_omega_omegaPlus1
#print axioms r1_interval_omega_omegaPlus2
#print axioms r1_endpoint_omegaSq
#print axioms r1_interval_omegaSq_omegaSqPlus2

end LogicUnity.CrossRepo.RnCarlson2016BasicLemmasDeferred
