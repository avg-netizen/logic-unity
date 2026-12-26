-- Origin: logic-unity, module LogicUnity.CrossRepo.RnGeneralWallShiftKappa; 138 of 1647 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnKappaIndex
import Proofs.N61.StrictRows

/-! # RnGeneralWallShiftKappa

28 of the 104 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnGeneralWallShiftKappa:
`Mx`, `evN`, `SameTypeN`, `rows_le_N`, `eval_congrN`, `TblN`, `tblN`, `diagN`, `diagN_scope`, `evN_diag`,
`sameTypeN_of_tbl`, `wall_not_rows_N`.
-/

namespace LogicUnity.CrossRepo.RnGeneralWallShiftKappa

open Classical Ordinal OriginalProblems.Patterns Proofs.N61

open LogicUnity.CrossRepo.RnKappaIndex (Laws Wall)

open scoped Ordinal

private abbrev O := Ordinal.{0}

abbrev Mx := OriginalProblems.Patterns.Matrix

section Language

variable (rows : Rows) (level : ℕ)

/-- Evaluation in the pure-`R_level` language. -/
abbrev evN (p : Mx) (v : ℕ → O) : Prop := p.eval rows (· ≤ level) false v

/-- Equal atomic `{≤, rows 1, ..., rows level}`-types on the first `N` slots. -/
def SameTypeN (N : ℕ) (u w : ℕ → O) : Prop :=
  ∀ i < N, ∀ j < N,
    (u i ≤ u j ↔ w i ≤ w j) ∧
    ∀ k, 1 ≤ k → k ≤ level → (rows k (u i) (u j) ↔ rows k (w i) (w j))

variable {rows level}

theorem rows_le_N (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level) {a b : O}
    (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

theorem rows_down_N (hR : presents (· ≤ level) false rows) {j k : ℕ}
    (hj : j ≤ level) (hk : k ≤ level) (hjk : j ≤ k) {a b : O} (h : rows k a b) :
    rows j a b :=
  Proofs.N61.presented_row_down hR hj hk hjk h

theorem eval_congrN (hR : presents (· ≤ level) false rows) :
    ∀ (p : Mx) (m : ℕ) (u w : ℕ → O), p.inScope m → SameTypeN rows level m u w →
      (evN rows level p u ↔ evN rows level p w)
  | .eqn i j, _, u, w, hs, h => by
      simp only [evN, OriginalProblems.Patterns.Matrix.eval]
      rw [le_antisymm_iff, le_antisymm_iff, (h i hs.1 j hs.2).1, (h j hs.2 i hs.1).1]
  | .le i j, _, _, _, hs, h => (h i hs.1 j hs.2).1
  | .row k i j, _, u, w, hs, h => by
      simp only [evN, OriginalProblems.Patterns.Matrix.eval]
      by_cases hk : k ≤ level
      · by_cases hk0 : k = 0
        · subst hk0
          rw [hR.1, hR.1]
          exact and_congr_right fun _ => (h i hs.1 j hs.2).1
        · exact and_congr_right fun _ => (h i hs.1 j hs.2).2 k (by omega) hk
      · exact iff_of_false (fun h' => hk h'.1) (fun h' => hk h'.1)
  | .add _ _ _, _, _, _, _, _ => by
      simp only [evN, OriginalProblems.Patterns.Matrix.eval]
      exact iff_of_false (fun h' => Bool.false_ne_true h'.1) (fun h' => Bool.false_ne_true h'.1)
  | .neg p, m, u, w, hs, h => not_congr (eval_congrN hR p m u w hs h)
  | .conj p q, m, u, w, hs, h =>
      and_congr (eval_congrN hR p m u w hs.1 h) (eval_congrN hR q m u w hs.2 h)

end Language

/-- True sentence `x₀ ≤ x₀`. -/
def ttN : Mx := .le 0 0

def conjLN : List Mx → Mx
  | [] => ttN
  | p :: ps => .conj p (conjLN ps)

def litN (b : Bool) (p : Mx) : Mx := if b then p else .neg p

section Definability

variable {rows : Rows} {level : ℕ}

theorem evN_tt (v : ℕ → O) : evN rows level ttN v := le_refl (v 0)

theorem evN_conjL (v : ℕ → O) : ∀ l : List Mx, evN rows level (conjLN l) v ↔ ∀ p ∈ l, evN rows level p v
  | [] => iff_of_true (evN_tt v) (fun _ h => absurd h List.not_mem_nil)
  | p :: ps => by
      change evN rows level p v ∧ evN rows level (conjLN ps) v ↔ _
      rw [evN_conjL v ps, List.forall_mem_cons]

theorem conjLN_scope {N : ℕ} (hN : 0 < N) : ∀ l : List Mx, (∀ p ∈ l, p.inScope N) →
    (conjLN l).inScope N
  | [], _ => ⟨hN, hN⟩
  | p :: ps, h => ⟨h p (List.mem_cons_self ..),
      conjLN_scope hN ps (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem litN_scope {N : ℕ} (b : Bool) {p : Mx} (h : p.inScope N) : (litN b p).inScope N := by
  cases b <;> simpa [litN, OriginalProblems.Patterns.Matrix.inScope] using h

theorem evN_lit (b : Bool) (p : Mx) (v : ℕ → O) :
    evN rows level (litN b p) v ↔ (evN rows level p v ↔ b = true) := by
  cases b <;> simp [litN, evN, OriginalProblems.Patterns.Matrix.eval]

theorem decide_eq_iffN (P : Prop) (b : Bool) : decide P = b ↔ (P ↔ b = true) := by
  cases b <;> simp

/-- Atomic tables on `N` slots for rows `1..level`. -/
abbrev TblN (level N : ℕ) := Fin N → Fin N → Bool × (Fin level → Bool)

variable (rows level) in
noncomputable def tblN (N : ℕ) (u : ℕ → O) : TblN level N := fun i j =>
  (decide (u i ≤ u j), fun r => decide (rows (r.val + 1) (u i) (u j)))

def cellN (level i j : ℕ) (b : Bool × (Fin level → Bool)) : Mx :=
  .conj (litN b.1 (.le i j))
    (conjLN ((List.finRange level).map fun r => litN (b.2 r) (.row (r.val + 1) i j)))

def pairsNN (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i => (List.finRange N).map fun j => (i, j)

theorem mem_pairsNN {N : ℕ} (i j : Fin N) : (i, j) ∈ pairsNN N := by
  simp [pairsNN]

/-- Complete atomic diagram of a table `T : TblN level N`. -/
def diagN {N : ℕ} (T : TblN level N) : Mx :=
  conjLN ((pairsNN N).map fun ij => cellN level ij.1 ij.2 (T ij.1 ij.2))

theorem cellN_scope {N : ℕ} (hN : 0 < N) {i j : ℕ} (hi : i < N) (hj : j < N)
    (b : Bool × (Fin level → Bool)) : (cellN level i j b).inScope N := by
  refine ⟨litN_scope _ ⟨hi, hj⟩, conjLN_scope hN _ ?_⟩
  intro p hp
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hp
  exact litN_scope _ ⟨hi, hj⟩

theorem diagN_scope {N : ℕ} (hN : 0 < N) (T : TblN level N) : (diagN T).inScope N := by
  apply conjLN_scope hN
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.1 hp
  exact cellN_scope hN i.isLt j.isLt _

theorem evN_cell (i j : ℕ) (b : Bool × (Fin level → Bool)) (u : ℕ → O) :
    evN rows level (cellN level i j b) u ↔
      ((u i ≤ u j ↔ b.1 = true) ∧
       ∀ r : Fin level, (rows (r.val + 1) (u i) (u j) ↔ b.2 r = true)) := by
  change evN rows level (litN b.1 (.le i j)) u ∧
    evN rows level (conjLN ((List.finRange level).map fun r => litN (b.2 r) (.row (r.val + 1) i j))) u ↔ _
  rw [evN_lit, evN_conjL]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa [evN, OriginalProblems.Patterns.Matrix.eval] using h1, fun r => ?_⟩
    have hr := (evN_lit (rows := rows) (level := level) (b.2 r) (.row (r.val + 1) i j) u).1
      (h2 _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩))
    have hle : r.val + 1 ≤ level := r.isLt
    simpa [evN, OriginalProblems.Patterns.Matrix.eval, hle] using hr
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa [evN, OriginalProblems.Patterns.Matrix.eval] using h1, ?_⟩
    intro p hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hp
    rw [evN_lit]
    have hle : r.val + 1 ≤ level := r.isLt
    simpa [evN, OriginalProblems.Patterns.Matrix.eval, hle] using h2 r

theorem evN_diag {N : ℕ} (T : TblN level N) (u : ℕ → O) :
    evN rows level (diagN T) u ↔ tblN rows level N u = T := by
  rw [diagN, evN_conjL]
  constructor
  · intro h
    funext i j
    have hc := (evN_cell (rows := rows) (level := level) i j (T i j) u).1
      (h _ (List.mem_map.2 ⟨(i, j), mem_pairsNN i j, rfl⟩))
    simp only [tblN]
    rcases hT : T i j with ⟨a, f⟩
    rw [hT] at hc
    simp only [Prod.mk.injEq]
    refine ⟨(decide_eq_iffN _ _).2 hc.1, funext fun r => (decide_eq_iffN _ _).2 (hc.2 r)⟩
  · rintro rfl p hp
    obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.1 hp
    rw [evN_cell]
    simp [tblN]

theorem sameTypeN_of_tbl {N : ℕ} {u w : ℕ → O} (h : tblN rows level N u = tblN rows level N w) :
    SameTypeN rows level N u w := by
  intro i hi j hj
  have e := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
  simp only [tblN, Prod.mk.injEq, decide_eq_decide] at e
  refine ⟨e.1, fun k hk1 hkl => ?_⟩
  have er := congrFun e.2 ⟨k - 1, by omega⟩
  simp only [decide_eq_decide] at er
  simpa [show k - 1 + 1 = k by omega] using er

end Definability

section ShiftAtoms

variable {rows : Rows} {level : ℕ}

theorem wall_not_rows_N {H : O} (hH : Wall (rows 1) H) (hR : presents (· ≤ level) false rows)
    (hl : 1 ≤ level) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) {u y : O} (hu : u ≤ H) (hy : H < y) :
    ¬ rows k u y :=
  fun h => hH u hu y hy (rows_down_N hR hl hkl hk1 h)

end ShiftAtoms

end LogicUnity.CrossRepo.RnGeneralWallShiftKappa
