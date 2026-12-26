-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCarlson2016BasicLemmasDeferred; 458 of 955 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnCarlsonIncompressible

/-! # RnCarlson2016BasicLemmasDeferred

19 of the 52 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCarlson2016BasicLemmasDeferred:
`CoversFixed`, `rows1_imp_rel1`, `rows2_imp_rel2Down`.
-/

namespace LogicUnity.CrossRepo.RnCarlson2016BasicLemmasDeferred

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open Order (IsSuccLimit)

open LogicUnity.CrossRepo.RnCarlsonIncompressible (IsCovering IsIsoOn isCovering_id)

open LogicUnity.CrossRepo.RnSerialCalibration (rows_le rows2_rows1)

open LogicUnity.CrossRepo.RnKappaIndex

open R1Calculator R1Calculator.PureR1

open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- `h` is a covering of `X ∪ Y` fixing `X` pointwise. -/
def CoversFixed (rows : Rows) (X Y : Finset O) (h : O → O) : Prop :=
  IsCovering rows (X ∪ Y) h ∧ ∀ x ∈ X, h x = x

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

end LogicUnity.CrossRepo.RnCarlson2016BasicLemmasDeferred
