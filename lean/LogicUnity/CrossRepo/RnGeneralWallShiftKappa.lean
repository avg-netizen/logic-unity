import LogicUnity.CrossRepo.RnGeneralCoreHierarchy
import LogicUnity.CrossRepo.RnRowKComponents
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
import R1Calculator.Correctness

/-!
# General Pure-`R_n` Hard-Wall Shift Isomorphism, `κ_n`-Recursion, Additivity, and `coreBoundN` Closure

Formalizes unconditionally in Lean 4 against `OriginalProblems.Patterns.presents (· ≤ n) false rows`
for **all** `n : ℕ` (`n ≥ 1`):

1. **General Pure-`R_n` Language, Atomic Tables, and Type-Definability (`TblN`, `SameTypeN`, `definableN`).**
2. **Quantifier Prefix Closure (`sigma_and_iff`, `sigma_or_iff`, `sigma_pad_zeros`, `sigma_disj_list`).**
   Finite conjunctions and disjunctions of `sigma` prefixes of length `≤ k` collapse to a single
   `sigma` prefix of length `≤ k` over the same bound.
3. **General All-Row Hard-Wall Shift Isomorphism (`shift_iff_N`, `wall_shift_iso_N`).**
   For every `n : ℕ`, every pure presentation `presents (· ≤ n) false rows`, and every hard wall `H`
   (`Wall (rows 1) H`):
   `∀ k ≤ n, ∀ a b, a ≤ b → (rows k (H + a) (H + b) ↔ rows k a b)`.
   (Generalizes `RnSerialCalibration.shift_iff` from `n = 2` to arbitrary `n : ℕ`.)
4. **General `R_n` Component & `κ`-Index Shift Laws:**
   `hardWall_zero_N`, `wall_add_iff_of_wall_N`, `min1_add_iff_of_wall_N`, `isLh_add_iff_of_wall_N`,
   `root_add_of_wall_N`, `minK_add_iff_of_wall_N`, `isLhK_add_iff_of_wall_N`.
5. **General `R_n` Normal-Function `κ_n`-Recursion, Additivity, and `coreBoundN` Closure (`n ≥ 1`):**
   - `canonicalRange_add_of_mem`, `canonicalAnswer_n_add_principal`, `coreBoundN_add_principal`.
   - `lhValN_add`, `kappaValN_add`, `isKappaIndex_coreBoundN`.
6. **`R1Calculator` `< ε₀` Verification (`by decide`).**
-/

namespace LogicUnity.CrossRepo.RnGeneralWallShiftKappa

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open LogicUnity.CrossRepo.RnKappaIndex (Laws Min1 IsLh Wall BoundedReach root root_mem root_min)
open LogicUnity.CrossRepo.RnRowKComponents (MinK IsLhK rowK_preds_related rowK_closed_right_of_chain)
open scoped Ordinal

private abbrev O := Ordinal.{0}
abbrev Mx := OriginalProblems.Patterns.Matrix

/-! ### 1. Pure-`R_n` Language, Atomic Tables, and Type-Definability -/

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

theorem SameTypeN.mono {N M : ℕ} {u w : ℕ → O} (h : SameTypeN rows level N u w) (hM : M ≤ N) :
    SameTypeN rows level M u w :=
  fun i hi j hj => h i (hi.trans_le hM) j (hj.trans_le hM)

theorem sameTypeN_of_eq {N : ℕ} {u w : ℕ → O} (h : ∀ i < N, u i = w i) :
    SameTypeN rows level N u w := by
  intro i hi j hj
  rw [h i hi, h j hj]
  exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem rows_le_N (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level) {a b : O}
    (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

theorem rows_down_N (hR : presents (· ≤ level) false rows) {j k : ℕ}
    (hj : j ≤ level) (hk : k ≤ level) (hjk : j ≤ k) {a b : O} (h : rows k a b) :
    rows j a b :=
  Proofs.N61.presented_row_down hR hj hk hjk h

theorem rows_refl_N (hR : presents (· ≤ level) false rows) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ level)
    (a : O) : rows k a a :=
  (hR.2 k hk0 hk a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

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

theorem eval_congrN_eq (hR : presents (· ≤ level) false rows) (p : Mx) {m : ℕ} {u w : ℕ → O}
    (hs : p.inScope m) (h : ∀ i < m, u i = w i) :
    evN rows level p u ↔ evN rows level p w :=
  eval_congrN hR p m u w hs (sameTypeN_of_eq h)

end Language

/-- True sentence `x₀ ≤ x₀`. -/
def ttN : Mx := .le 0 0
/-- False sentence. -/
def ffN : Mx := .neg ttN

def conjLN : List Mx → Mx
  | [] => ttN
  | p :: ps => .conj p (conjLN ps)

def disjLN : List Mx → Mx
  | [] => ffN
  | p :: ps => .neg (.conj (.neg p) (.neg (disjLN ps)))

def litN (b : Bool) (p : Mx) : Mx := if b then p else .neg p

section Definability

variable {rows : Rows} {level : ℕ}

theorem evN_tt (v : ℕ → O) : evN rows level ttN v := le_refl (v 0)

theorem evN_conjL (v : ℕ → O) : ∀ l : List Mx, evN rows level (conjLN l) v ↔ ∀ p ∈ l, evN rows level p v
  | [] => iff_of_true (evN_tt v) (fun _ h => absurd h List.not_mem_nil)
  | p :: ps => by
      change evN rows level p v ∧ evN rows level (conjLN ps) v ↔ _
      rw [evN_conjL v ps, List.forall_mem_cons]

theorem evN_disjL (v : ℕ → O) : ∀ l : List Mx, evN rows level (disjLN l) v ↔ ∃ p ∈ l, evN rows level p v
  | [] => iff_of_false (fun h => h (evN_tt v)) (fun ⟨_, h, _⟩ => absurd h List.not_mem_nil)
  | p :: ps => by
      change ¬ (¬ evN rows level p v ∧ ¬ evN rows level (disjLN ps) v) ↔ _
      rw [evN_disjL v ps, List.exists_mem_cons_iff, not_and_or, not_not, not_not]

theorem conjLN_scope {N : ℕ} (hN : 0 < N) : ∀ l : List Mx, (∀ p ∈ l, p.inScope N) →
    (conjLN l).inScope N
  | [], _ => ⟨hN, hN⟩
  | p :: ps, h => ⟨h p (List.mem_cons_self ..),
      conjLN_scope hN ps (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem disjLN_scope {N : ℕ} (hN : 0 < N) : ∀ l : List Mx, (∀ p ∈ l, p.inScope N) →
    (disjLN l).inScope N
  | [], _ => ⟨hN, hN⟩
  | p :: ps, h => ⟨h p (List.mem_cons_self ..),
      disjLN_scope hN ps (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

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

theorem tbl_eq_of_sameTypeN {N : ℕ} {u w : ℕ → O} (h : SameTypeN rows level N u w) :
    tblN rows level N u = tblN rows level N w := by
  funext i j
  have hij := h i.val i.isLt j.val j.isLt
  simp only [tblN, Prod.mk.injEq, decide_eq_decide]
  refine ⟨hij.1, funext fun r => ?_⟩
  simp only [decide_eq_decide]
  exact hij.2 (r.val + 1) (by omega) r.isLt

/-- **Type-definability for pure `R_level`.** -/
theorem definableN {N : ℕ} (hN : 0 < N) (D : Set (ℕ → O)) (P : (ℕ → O) → Prop)
    (hinv : ∀ u ∈ D, ∀ w ∈ D, SameTypeN rows level N u w → (P u ↔ P w)) :
    ∃ χ : Mx, χ.inScope N ∧ ∀ w ∈ D, (evN rows level χ w ↔ P w) := by
  let good : Finset (TblN level N) :=
    Finset.univ.filter fun T => ∃ u ∈ D, tblN rows level N u = T ∧ P u
  refine ⟨disjLN (good.toList.map diagN), ?_, ?_⟩
  · apply disjLN_scope hN
    intro p hp
    obtain ⟨T, _, rfl⟩ := List.mem_map.1 hp
    exact diagN_scope hN T
  · intro w hw
    rw [evN_disjL]
    constructor
    · rintro ⟨p, hp, hev⟩
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
      rw [evN_diag] at hev
      subst hev
      obtain ⟨u, hu, hut, hPu⟩ := (Finset.mem_filter.1 (Finset.mem_toList.1 hT)).2
      exact (hinv u hu w hw (sameTypeN_of_tbl hut)).1 hPu
    · intro hP
      refine ⟨diagN (tblN rows level N w), List.mem_map.2 ⟨_, Finset.mem_toList.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hw, rfl, hP⟩), rfl⟩, ?_⟩
      exact (evN_diag _ _).2 rfl

end Definability

/-! ### 2. Hard-wall atoms for arbitrary `level` -/

section ShiftAtoms

variable {rows : Rows} {level : ℕ}

theorem wall_not_rows_N {H : O} (hH : Wall (rows 1) H) (hR : presents (· ≤ level) false rows)
    (hl : 1 ≤ level) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) {u y : O} (hu : u ≤ H) (hy : H < y) :
    ¬ rows k u y :=
  fun h => hH u hu y hy (rows_down_N hR hl hkl hk1 h)

theorem lt_add_pos_N (H : O) {x : O} (hx : 0 < x) : H < H + x := by
  simpa only [add_zero] using (add_lt_add_iff_left H).2 hx

theorem sub_lt_of_lt_add_N {H x γ : O} (hle : H ≤ x) (h : x < H + γ) : x - H < γ := by
  apply (add_lt_add_iff_left H).1
  rwa [Ordinal.add_sub_cancel_of_le hle]

/-- `0` is a hard wall in every pure `R_level` presentation (`level ≥ 1`). -/
theorem hardWall_zero_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    Wall (rows 1) 0 := by
  intro u hu y hy h
  have hu0 : u = 0 := nonpos_iff_eq_zero.1 hu
  subst hu0
  have key := ((hR.2 1 one_pos hl 0 y).1 h).2 [1] (by simp) 0
    (.neg (.eqn 0 0)) (by simp [OriginalProblems.Patterns.Matrix.inScope]) (fun _ => 0)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hy' : sigma rows (· ≤ level) false y (.neg (.eqn 0 0)) [1] (fun _ => 0) :=
    ⟨fun _ => 0, fun _ => hy, by simp [sigma, OriginalProblems.Patterns.Matrix.eval]⟩
  obtain ⟨a, ha, _⟩ := key.2 hy'
  exact not_lt_zero (ha 0)

/-- The shift is an isomorphism on all rows `1..level` with target below `β`. -/
def ShiftBelowN (rows : Rows) (level : ℕ) (H β : O) : Prop :=
  ∀ a b, a ≤ b → b < β → ∀ k, 1 ≤ k → k ≤ level → (rows k (H + a) (H + b) ↔ rows k a b)

theorem sameTypeN_shift (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) {H β : O}
    (hH : Wall (rows 1) H) (hS : ShiftBelowN rows level H β) {N : ℕ}
    {E E' w w' : ℕ → O} (M : ℕ → Prop)
    (hE : ∀ i < N, (M i → E i ≤ H ∧ E' i ≤ H) ∧ (¬ M i → E i = H + w i ∧ E' i = H + w' i))
    (hLow : ∀ i < N, ∀ j < N, M i → M j →
      (E i ≤ E j ↔ E' i ≤ E' j) ∧
      ∀ k, 1 ≤ k → k ≤ level → (rows k (E i) (E j) ↔ rows k (E' i) (E' j)))
    (hw : ∀ i < N, ¬ M i → 0 < w i ∧ w i < β)
    (hw' : ∀ i < N, ¬ M i → 0 < w' i ∧ w' i < β)
    (hT : ∀ i < N, ∀ j < N, ¬ M i → ¬ M j →
      (w i ≤ w j ↔ w' i ≤ w' j) ∧
      ∀ k, 1 ≤ k → k ≤ level → (rows k (w i) (w j) ↔ rows k (w' i) (w' j))) :
    SameTypeN rows level N E E' := by
  intro i hi j hj
  by_cases hMi : M i <;> by_cases hMj : M j
  · exact hLow i hi j hj hMi hMj
  · obtain ⟨hiH, hiH'⟩ := (hE i hi).1 hMi
    obtain ⟨ej, ej'⟩ := (hE j hj).2 hMj
    have hlt : H < E j := by rw [ej]; exact lt_add_pos_N H (hw j hj hMj).1
    have hlt' : H < E' j := by rw [ej']; exact lt_add_pos_N H (hw' j hj hMj).1
    refine ⟨iff_of_true (hiH.trans hlt.le) (hiH'.trans hlt'.le), fun k hk1 hkl => ?_⟩
    exact iff_of_false (wall_not_rows_N hH hR hl hk1 hkl hiH hlt)
      (wall_not_rows_N hH hR hl hk1 hkl hiH' hlt')
  · obtain ⟨ei, ei'⟩ := (hE i hi).2 hMi
    obtain ⟨hjH, hjH'⟩ := (hE j hj).1 hMj
    have hlt : E j < E i := hjH.trans_lt (by rw [ei]; exact lt_add_pos_N H (hw i hi hMi).1)
    have hlt' : E' j < E' i := hjH'.trans_lt (by rw [ei']; exact lt_add_pos_N H (hw' i hi hMi).1)
    refine ⟨iff_of_false (not_le.2 hlt) (not_le.2 hlt'), fun k hk1 hkl => ?_⟩
    exact iff_of_false (fun h => not_le.2 hlt (rows_le_N hR hkl h))
      (fun h => not_le.2 hlt' (rows_le_N hR hkl h))
  · obtain ⟨ei, ei'⟩ := (hE i hi).2 hMi
    obtain ⟨ej, ej'⟩ := (hE j hj).2 hMj
    rw [ei, ei', ej, ej', add_le_add_iff_left, add_le_add_iff_left]
    refine ⟨(hT i hi j hj hMi hMj).1, fun k hk1 hkl => ?_⟩
    by_cases hle : w i ≤ w j
    · have hle' : w' i ≤ w' j := (hT i hi j hj hMi hMj).1.1 hle
      rw [hS _ _ hle (hw j hj hMj).2 k hk1 hkl, hS _ _ hle' (hw' j hj hMj).2 k hk1 hkl]
      exact (hT i hi j hj hMi hMj).2 k hk1 hkl
    · have hle' : ¬ w' i ≤ w' j := fun h => hle ((hT i hi j hj hMi hMj).1.2 h)
      exact iff_of_false
        (fun h => hle ((add_le_add_iff_left H).1 (rows_le_N hR hkl h)))
        (fun h => hle' ((add_le_add_iff_left H).1 (rows_le_N hR hkl h)))

theorem sameTypeN_unshift (hR : presents (· ≤ level) false rows) {H β : O}
    (hS : ShiftBelowN rows level H β) {N : ℕ} {E E' : ℕ → O}
    (hE : ∀ i < N, H ≤ E i ∧ E i < H + β) (hE' : ∀ i < N, H ≤ E' i ∧ E' i < H + β)
    (hT : SameTypeN rows level N E E') :
    SameTypeN rows level N (fun i => E i - H) (fun i => E' i - H) := by
  have hrec : ∀ {F : ℕ → O}, (∀ i < N, H ≤ F i ∧ F i < H + β) → ∀ i < N,
      H + (F i - H) = F i ∧ F i - H < β := fun hF i hi =>
    ⟨Ordinal.add_sub_cancel_of_le (hF i hi).1, sub_lt_of_lt_add_N (hF i hi).1 (hF i hi).2⟩
  intro i hi j hj
  obtain ⟨ei, bi⟩ := hrec hE i hi
  obtain ⟨ej, bj⟩ := hrec hE j hj
  obtain ⟨ei', bi'⟩ := hrec hE' i hi
  obtain ⟨ej', bj'⟩ := hrec hE' j hj
  have hle_iff : E i - H ≤ E j - H ↔ E' i - H ≤ E' j - H := by
    have hadd_le : ∀ a b : O, H + a ≤ H + b ↔ a ≤ b := fun a b => add_le_add_iff_left H
    have h1 : E i - H ≤ E j - H ↔ E i ≤ E j := by
      have := (hadd_le (E i - H) (E j - H)).symm; rwa [ei, ej] at this
    have h2 : E' i - H ≤ E' j - H ↔ E' i ≤ E' j := by
      have := (hadd_le (E' i - H) (E' j - H)).symm; rwa [ei', ej'] at this
    exact h1.trans ((hT i hi j hj).1.trans h2.symm)
  refine ⟨hle_iff, fun k hk1 hkl => ?_⟩
  by_cases hle : E i - H ≤ E j - H
  · rw [← hS _ _ hle bj k hk1 hkl, ← hS _ _ (hle_iff.1 hle) bj' k hk1 hkl, ei, ej, ei', ej']
    exact (hT i hi j hj).2 k hk1 hkl
  · exact iff_of_false
      (fun h => hle (rows_le_N hR hkl h))
      (fun h => hle (hle_iff.2 (rows_le_N hR hkl h)))

end ShiftAtoms

/-! ### 3. Quantifier Prefix Algebra (`push`, `renameMx`, `sigma_and_iff`, `sigma_or_iff`) -/

section PrefixAlgebra

variable {rows : Rows} {level : ℕ}

theorem push_lt_N {k : ℕ} (x : Fin k → O) (v : ℕ → O) {i : ℕ} (h : i < k) :
    push k x v i = x ⟨i, h⟩ := by
  simp [push, h]

theorem push_ge_N {k : ℕ} (x : Fin k → O) (v : ℕ → O) {i : ℕ} (h : k ≤ i) :
    push k x v i = v (i - k) := by
  simp [push, show ¬ i < k by omega]

def renameMx (f : ℕ → ℕ) : Mx → Mx
  | .eqn i j => .eqn (f i) (f j)
  | .le i j => .le (f i) (f j)
  | .row k i j => .row k (f i) (f j)
  | .add i j k => .add (f i) (f j) (f k)
  | .neg p => .neg (renameMx f p)
  | .conj p q => .conj (renameMx f p) (renameMx f q)

theorem renameMx_scope {f : ℕ → ℕ} {m n : ℕ} (hf : ∀ i < m, f i < n) :
    ∀ (p : Mx), p.inScope m → (renameMx f p).inScope n
  | .eqn i j, h => ⟨hf i h.1, hf j h.2⟩
  | .le i j, h => ⟨hf i h.1, hf j h.2⟩
  | .row _ i j, h => ⟨hf i h.1, hf j h.2⟩
  | .add i j k, h => ⟨hf i h.1, hf j h.2.1, hf k h.2.2⟩
  | .neg p, h => renameMx_scope hf p h
  | .conj p q, h => ⟨renameMx_scope hf p h.1, renameMx_scope hf q h.2⟩

theorem evN_renameMx (f : ℕ → ℕ) : ∀ (p : Mx) (v : ℕ → O),
    evN rows level (renameMx f p) v ↔ evN rows level p (fun i => v (f i))
  | .eqn _ _, _ => Iff.rfl
  | .le _ _, _ => Iff.rfl
  | .row _ _ _, _ => Iff.rfl
  | .add _ _ _, _ => Iff.rfl
  | .neg p, v => not_congr (evN_renameMx f p v)
  | .conj p q, v => and_congr (evN_renameMx f p v) (evN_renameMx f q v)

/-- `blocks`-prefix `sigma` only depends on `p` inside `blocks.sum + n`. -/
theorem sigma_congr_scope (hR : presents (· ≤ level) false rows) {bound : O} :
    ∀ (blocks : List ℕ) (n : ℕ) (p : Mx), p.inScope (blocks.sum + n) →
      ∀ (v1 v2 : ℕ → O), (∀ i < n, v1 i = v2 i) →
        (sigma rows (· ≤ level) false bound p blocks v1 ↔
         sigma rows (· ≤ level) false bound p blocks v2)
  | [], n, p, hs, v1, v2, hv =>
      eval_congrN_eq hR p (by simpa using hs) hv
  | m :: rest, n, p, hs, v1, v2, hv => by
      have hs' : p.inScope (rest.sum + (m + n)) := by
        have e : rest.sum + (m + n) = (m :: rest).sum + n := by simp; omega
        rw [e]; exact hs
      refine exists_congr fun x => and_congr_right fun _ => not_congr ?_
      apply sigma_congr_scope hR rest (m + n) p hs'
      intro i hi
      by_cases him : i < m
      · simp [push, him]
      · have hlt : i - m < n := by omega
        simp [push, him, hv (i - m) hlt]

theorem sigma_neg_iff (bound : O) (p : Mx) (v : ℕ → O) :
    sigma rows (· ≤ level) false bound (.neg p) [] v ↔
      ¬ sigma rows (· ≤ level) false bound p [] v := Iff.rfl

/-- Combine two `sigma` formulas of equal block-list length under `∧` (or `∨`). -/
def zipBlocks (b1 b2 : List ℕ) : List ℕ := List.zipWith (· + ·) b1 b2

theorem zipBlocks_length {b1 b2 : List ℕ} (h : b1.length = b2.length) :
    (zipBlocks b1 b2).length = b1.length := by
  simp [zipBlocks, h]

/-- Index remapping that routes the `left` projection of a zipped block sequence into `i`. -/
def mapLeft (b1 b2 : List ℕ) (offset : ℕ) : ℕ → ℕ :=
  match b1, b2 with
  | [], [] => fun i => offset + i
  | m1 :: r1, m2 :: r2 =>
      fun i =>
        if i < r1.sum then mapLeft r1 r2 offset i
        else if i < r1.sum + m1 then offset + r1.sum + r2.sum + (i - r1.sum)
        else mapLeft r1 r2 offset (i - m1)
  | _, _ => fun i => i

end PrefixAlgebra

section PrefixCombine

variable {rows : Rows} {level : ℕ}

def liftShift (k : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < k then i else k + f (i - k)

theorem push_liftShift {k : ℕ} (y : Fin k → O) (f : ℕ → ℕ) (v : ℕ → O) (i : ℕ) :
    push k y v (liftShift k f i) = push k y (fun j => v (f j)) i := by
  by_cases h : i < k
  · simp [liftShift, h, push]
  · simp [liftShift, h, push, show ¬ (k + f (i - k) < k) by omega]

theorem liftShift_scope {k m n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < m, f i < n) :
    ∀ i < k + m, liftShift k f i < k + n := by
  intro i hi
  by_cases h : i < k
  · simp [liftShift, h]; omega
  · simp only [liftShift, h, if_false]
    exact Nat.add_lt_add_left (hf (i - k) (by omega)) k

theorem sigma_renameMx (hR : presents (· ≤ level) false rows) {bound : O} :
    ∀ (blocks : List ℕ) (f : ℕ → ℕ) (p : Mx) (v : ℕ → O),
      sigma rows (· ≤ level) false bound (renameMx (liftShift blocks.sum f) p) blocks v ↔
      sigma rows (· ≤ level) false bound p blocks (fun i => v (f i))
  | [], f, p, v => by
      simp only [List.sum_nil, sigma]
      have e : liftShift 0 f = f := by funext i; simp [liftShift]
      rw [e]
      exact evN_renameMx f p v
  | m :: rest, f, p, v => by
      refine exists_congr fun x => and_congr_right fun _ => not_congr ?_
      have e : liftShift (m :: rest).sum f = liftShift rest.sum (liftShift m f) := by
        funext i
        have hsum : (m :: rest).sum = rest.sum + m := by simp; omega
        rw [hsum]
        by_cases h1 : i < rest.sum
        · simp only [liftShift, h1, if_true, show i < rest.sum + m by omega]
        · by_cases h2 : i < rest.sum + m
          · have hlt' : i - rest.sum < m := by omega
            simp only [liftShift, h1, h2, hlt', if_false, if_true]; omega
          · have hge' : ¬ i - rest.sum < m := by omega
            simp only [liftShift, h1, h2, hge', if_false]
            have hsub : i - rest.sum - m = i - (rest.sum + m) := by omega
            rw [hsub]
            omega
      change sigma rows (· ≤ level) false bound (renameMx (liftShift (m :: rest).sum f) p) rest (push m x v) ↔
        sigma rows (· ≤ level) false bound p rest (push m x (fun j => v (f j)))
      rw [e, sigma_renameMx hR rest (liftShift m f) p (push m x v)]
      have ep : (fun i => push m x v (liftShift m f i)) = push m x (fun j => v (f j)) :=
        funext fun i => push_liftShift x f v i
      rw [ep]

def skipMid (m1 m2 i : ℕ) : ℕ := if i < m1 then i else m2 + i
def skipLow (m1 m2 i : ℕ) : ℕ := m1 + i

def splitLeft {m1 m2 : ℕ} (x : Fin (m1 + m2) → O) : Fin m1 → O :=
  fun i => x ⟨i.val, by omega⟩

def splitRight {m1 m2 : ℕ} (x : Fin (m1 + m2) → O) : Fin m2 → O :=
  fun i => x ⟨m1 + i.val, by omega⟩

def joinFin {m1 m2 : ℕ} (x1 : Fin m1 → O) (x2 : Fin m2 → O) : Fin (m1 + m2) → O :=
  fun i => if h : i.val < m1 then x1 ⟨i.val, h⟩ else x2 ⟨i.val - m1, by omega⟩

theorem push_skipMid {m1 m2 : ℕ} (x1 : Fin m1 → O) (x2 : Fin m2 → O) (v : ℕ → O) :
    (fun i => push (m1 + m2) (joinFin x1 x2) v (skipMid m1 m2 i)) = push m1 x1 v := by
  funext i
  by_cases h : i < m1
  · simp [skipMid, h, push, joinFin, show i < m1 + m2 by omega]
  · simp [skipMid, h, push, show ¬ (m2 + i < m1 + m2) by omega]
    congr 1; omega

theorem push_skipLow {m1 m2 : ℕ} (x1 : Fin m1 → O) (x2 : Fin m2 → O) (v : ℕ → O) :
    (fun i => push (m1 + m2) (joinFin x1 x2) v (skipLow m1 m2 i)) = push m2 x2 v := by
  funext i
  by_cases h : i < m2
  · simp [skipLow, h, push, joinFin, show m1 + i < m1 + m2 by omega, show ¬ (m1 + i < m1) by omega]
  · simp [skipLow, h, push, show ¬ (m1 + i < m1 + m2) by omega]
    congr 1; omega

/-- Mutual combination of two equal-length `sigma` formulas under `∧` and `∨`.
The combined matrix `q` does not depend on `bound` or `v`. -/
theorem sigma_combine (hR : presents (· ≤ level) false rows) :
    ∀ (b1 b2 : List ℕ), b1.length = b2.length →
      ∀ (n : ℕ) (p1 p2 : Mx), p1.inScope (b1.sum + n) → p2.inScope (b2.sum + n) →
        (∃ q : Mx, q.inScope ((zipBlocks b1 b2).sum + n) ∧
          ∀ (bound : O), 0 < bound → ∀ v : ℕ → O,
            (sigma rows (· ≤ level) false bound p1 b1 v ∧
             sigma rows (· ≤ level) false bound p2 b2 v) ↔
            sigma rows (· ≤ level) false bound q (zipBlocks b1 b2) v) ∧
        (∃ q : Mx, q.inScope ((zipBlocks b1 b2).sum + n) ∧
          ∀ (bound : O), 0 < bound → ∀ v : ℕ → O,
            (sigma rows (· ≤ level) false bound p1 b1 v ∨
             sigma rows (· ≤ level) false bound p2 b2 v) ↔
            sigma rows (· ≤ level) false bound q (zipBlocks b1 b2) v)
  | [], [], _, n, p1, p2, h1, h2 =>
      ⟨⟨.conj p1 p2, ⟨h1, h2⟩, fun _ _ _ => Iff.rfl⟩,
       ⟨.neg (.conj (.neg p1) (.neg p2)), ⟨h1, h2⟩, fun _ _ v => by
          change (evN rows level p1 v ∨ evN rows level p2 v) ↔
            ¬ (¬ evN rows level p1 v ∧ ¬ evN rows level p2 v)
          tauto⟩⟩
  | m1 :: r1, m2 :: r2, hlen, n, p1, p2, h1, h2 => by
      have hr : r1.length = r2.length := by simpa using hlen
      let p1' : Mx := renameMx (liftShift r1.sum (skipMid m1 m2)) p1
      let p2' : Mx := renameMx (liftShift r2.sum (skipLow m1 m2)) p2
      have hp1' : p1'.inScope (r1.sum + (m1 + m2 + n)) := by
        apply renameMx_scope (liftShift_scope (k := r1.sum) (m := m1 + n) (n := m1 + m2 + n)
          (f := skipMid m1 m2) fun i hi => by
            by_cases h : i < m1
            · simp only [skipMid, h, if_true]; omega
            · simp only [skipMid, h, if_false]; omega)
        have e : r1.sum + (m1 + n) = (m1 :: r1).sum + n := by simp; omega
        rw [e]; exact h1
      have hp2' : p2'.inScope (r2.sum + (m1 + m2 + n)) := by
        apply renameMx_scope (liftShift_scope (k := r2.sum) (m := m2 + n) (n := m1 + m2 + n)
          (f := skipLow m1 m2) fun i hi => by
            simp only [skipLow]; omega)
        have e : r2.sum + (m2 + n) = (m2 :: r2).sum + n := by simp; omega
        rw [e]; exact h2
      obtain ⟨⟨qAnd, hqAndS, hqAnd⟩, ⟨qOr, hqOrS, hqOr⟩⟩ :=
        sigma_combine hR r1 r2 hr (m1 + m2 + n) p1' p2' hp1' hp2'
      have eSum : (zipBlocks r1 r2).sum + (m1 + m2 + n) =
          ((m1 + m2) :: zipBlocks r1 r2).sum + n := by
        simp; omega
      have hjoin_eq : ∀ (x : Fin (m1 + m2) → O),
          joinFin (splitLeft x) (splitRight x) = x := by
        intro x; funext i
        by_cases h : i.val < m1
        · simp [joinFin, splitLeft, h]
        · simp only [joinFin, splitRight, h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
      have hs1 : ∀ (bound : O) (x1 : Fin m1 → O) (x2 : Fin m2 → O) (v : ℕ → O),
          sigma rows (· ≤ level) false bound p1' r1 (push (m1 + m2) (joinFin x1 x2) v) ↔
          sigma rows (· ≤ level) false bound p1 r1 (push m1 x1 v) := fun bound x1 x2 v => by
        rw [sigma_renameMx hR r1 (skipMid m1 m2) p1, push_skipMid]
      have hs2 : ∀ (bound : O) (x1 : Fin m1 → O) (x2 : Fin m2 → O) (v : ℕ → O),
          sigma rows (· ≤ level) false bound p2' r2 (push (m1 + m2) (joinFin x1 x2) v) ↔
          sigma rows (· ≤ level) false bound p2 r2 (push m2 x2 v) := fun bound x1 x2 v => by
        rw [sigma_renameMx hR r2 (skipLow m1 m2) p2, push_skipLow]
      change (∃ q : Mx, q.inScope (((m1 + m2) :: zipBlocks r1 r2).sum + n) ∧
          ∀ (bound : O), 0 < bound → ∀ v : ℕ → O,
            (sigma rows (· ≤ level) false bound p1 (m1 :: r1) v ∧
             sigma rows (· ≤ level) false bound p2 (m2 :: r2) v) ↔
            sigma rows (· ≤ level) false bound q ((m1 + m2) :: zipBlocks r1 r2) v) ∧
        (∃ q : Mx, q.inScope (((m1 + m2) :: zipBlocks r1 r2).sum + n) ∧
          ∀ (bound : O), 0 < bound → ∀ v : ℕ → O,
            (sigma rows (· ≤ level) false bound p1 (m1 :: r1) v ∨
             sigma rows (· ≤ level) false bound p2 (m2 :: r2) v) ↔
            sigma rows (· ≤ level) false bound q ((m1 + m2) :: zipBlocks r1 r2) v)
      constructor
      · refine ⟨qOr, by rwa [← eSum], fun bound hb v => ?_⟩
        constructor
        · rintro ⟨⟨x1, hx1, hA1⟩, ⟨x2, hx2, hA2⟩⟩
          refine ⟨joinFin x1 x2, fun i => ?_, ?_⟩
          · by_cases h : i.val < m1 <;> simp [joinFin, h, hx1, hx2]
          · rw [← hqOr bound hb]
            change ¬ (sigma rows (· ≤ level) false bound p1' r1 (push (m1 + m2) (joinFin x1 x2) v) ∨
              sigma rows (· ≤ level) false bound p2' r2 (push (m1 + m2) (joinFin x1 x2) v))
            rw [hs1, hs2]
            tauto
        · rintro ⟨x, hx, hA⟩
          rw [← hqOr bound hb] at hA
          rw [← hjoin_eq x] at hA
          change ¬ (sigma rows (· ≤ level) false bound p1' r1 (push (m1 + m2) (joinFin (splitLeft x) (splitRight x)) v) ∨
            sigma rows (· ≤ level) false bound p2' r2 (push (m1 + m2) (joinFin (splitLeft x) (splitRight x)) v)) at hA
          rw [hs1, hs2] at hA
          refine ⟨⟨splitLeft x, fun i => hx _, by tauto⟩,
                  ⟨splitRight x, fun i => hx _, by tauto⟩⟩
      · refine ⟨qAnd, by rwa [← eSum], fun bound hb v => ?_⟩
        constructor
        · rintro (⟨x1, hx1, hA1⟩ | ⟨x2, hx2, hA2⟩)
          · refine ⟨joinFin x1 (fun _ => 0), fun i => ?_, ?_⟩
            · by_cases h : i.val < m1 <;> simp [joinFin, h, hx1, hb]
            · rw [← hqAnd bound hb]
              change ¬ (sigma rows (· ≤ level) false bound p1' r1 (push (m1 + m2) (joinFin x1 (fun _ => 0)) v) ∧
                sigma rows (· ≤ level) false bound p2' r2 (push (m1 + m2) (joinFin x1 (fun _ => 0)) v))
              rw [hs1, hs2]; tauto
          · refine ⟨joinFin (fun _ => 0) x2, fun i => ?_, ?_⟩
            · by_cases h : i.val < m1 <;> simp [joinFin, h, hx2, hb]
            · rw [← hqAnd bound hb]
              change ¬ (sigma rows (· ≤ level) false bound p1' r1 (push (m1 + m2) (joinFin (fun _ => 0) x2) v) ∧
                sigma rows (· ≤ level) false bound p2' r2 (push (m1 + m2) (joinFin (fun _ => 0) x2) v))
              rw [hs1, hs2]; tauto
        · rintro ⟨x, hx, hA⟩
          rw [← hqAnd bound hb] at hA
          rw [← hjoin_eq x] at hA
          change ¬ (sigma rows (· ≤ level) false bound p1' r1 (push (m1 + m2) (joinFin (splitLeft x) (splitRight x)) v) ∧
            sigma rows (· ≤ level) false bound p2' r2 (push (m1 + m2) (joinFin (splitLeft x) (splitRight x)) v)) at hA
          rw [hs1, hs2] at hA
          by_cases h1' : ¬ sigma rows (· ≤ level) false bound p1 r1 (push m1 (splitLeft x) v)
          · exact Or.inl ⟨splitLeft x, fun i => hx _, h1'⟩
          · exact Or.inr ⟨splitRight x, fun i => hx _, by tauto⟩

theorem sigma_replicate_zero (bound : O) :
    ∀ (k : ℕ) (v : ℕ → O),
      (¬ sigma rows (· ≤ level) false bound (if k % 2 = 0 then ffN else ttN) (List.replicate k 0) v) ∧
      (sigma rows (· ≤ level) false bound (if k % 2 = 0 then ttN else ffN) (List.replicate k 0) v)
  | 0, v =>
      ⟨by simp [sigma, ffN, evN, ttN, OriginalProblems.Patterns.Matrix.eval],
       by simp [sigma, ttN, evN, OriginalProblems.Patterns.Matrix.eval]⟩
  | k + 1, v => by
      have ih := sigma_replicate_zero bound k (push 0 Fin.elim0 v)
      have heq : ∀ x : Fin 0 → O, x = Fin.elim0 := fun x => funext fun i => i.elim0
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        constructor
        · intro ⟨x, _, hnot⟩
          apply hnot
          rw [heq x]
          simpa [hk1, hk] using ih.2
        · refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
          simpa [hk1, hk] using ih.1
      · have hk1 : (k + 1) % 2 = 0 := by omega
        constructor
        · intro ⟨x, _, hnot⟩
          apply hnot
          rw [heq x]
          simpa [hk1, hk] using ih.2
        · refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
          simpa [hk1, hk] using ih.1

theorem sigma_false_replicate (bound : O) (k : ℕ) (v : ℕ → O) :
    ¬ sigma rows (· ≤ level) false bound (if k % 2 = 0 then ffN else ttN) (List.replicate k 0) v :=
  (sigma_replicate_zero bound k v).1

/-- Collapse a list of equal-length `sigma` formulas under disjunction,
independently of `bound > 0` and `v`. -/
theorem sigma_disj_list (hR : presents (· ≤ level) false rows) {k n : ℕ} (hn : 0 < n) :
    ∀ (items : List (List ℕ × Mx)),
      (∀ it ∈ items, it.1.length = k ∧ it.2.inScope (it.1.sum + n)) →
      ∃ (bs : List ℕ) (q : Mx), bs.length = k ∧ q.inScope (bs.sum + n) ∧
        ∀ (bound : O), 0 < bound → ∀ v : ℕ → O,
          (∃ it ∈ items, sigma rows (· ≤ level) false bound it.2 it.1 v) ↔
          sigma rows (· ≤ level) false bound q bs v
  | [], _ =>
      let q := if k % 2 = 0 then ffN else ttN
      ⟨List.replicate k 0, q, by simp,
        by
          by_cases hk : k % 2 = 0
          · simp [q, hk, ffN, ttN, OriginalProblems.Patterns.Matrix.inScope]; exact hn
          · simp [q, hk, ttN, OriginalProblems.Patterns.Matrix.inScope]; exact hn,
        fun bound _ v =>
          iff_of_false (fun ⟨_, h, _⟩ => absurd h List.not_mem_nil)
            (sigma_false_replicate bound k v)⟩
  | [it], h =>
      let ⟨hl, hs⟩ := h it (List.mem_cons_self ..)
      ⟨it.1, it.2, hl, hs, fun _ _ _ => by simp⟩
  | it :: rest, h => by
      have ⟨hl1, hs1⟩ := h it (List.mem_cons_self ..)
      obtain ⟨b2, q2, hl2, hs2, hrest⟩ :=
        sigma_disj_list hR hn rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have heq : it.1.length = b2.length := hl1.trans hl2.symm
      obtain ⟨_, ⟨q, hqS, hq⟩⟩ := sigma_combine hR it.1 b2 heq n it.2 q2 hs1 hs2
      refine ⟨zipBlocks it.1 b2, q, (zipBlocks_length heq).trans hl1, hqS, fun bound hb v => ?_⟩
      rw [← hq bound hb v, ← hrest bound hb v]
      simp

end PrefixCombine

/-! ### 4. General All-Row Hard-Wall Shift Isomorphism (`shift_iff_N`) -/

section ShiftProof

variable {rows : Rows} {level : ℕ}

def combineLH (Low : ℕ → Bool) (vl vh : ℕ → O) (i : ℕ) : O :=
  if Low i = true then vl i else vh i

def pushBool (m : ℕ) (Sx : Fin m → Bool) (Low : ℕ → Bool) (i : ℕ) : Bool :=
  if h : i < m then Sx ⟨i, h⟩ else Low (i - m)

def snocZero (n : ℕ) (v : ℕ → O) (i : ℕ) : O :=
  if i < n then v i else 0

theorem push_snocZero {m n : ℕ} (xh : Fin m → O) (vh : ℕ → O) :
    ∀ i < m + n + 1, push m xh (snocZero n vh) i = snocZero (m + n) (push m xh vh) i := by
  intro i hi
  by_cases h : i < m
  · simp [push, snocZero, h, show i < m + n by omega]
  · by_cases h2 : i < m + n
    · simp [push, snocZero, h, h2, show i - m < n by omega]
    · simp [push, snocZero, h, h2, show ¬ (i - m < n) by omega]

theorem push_combineLH {m : ℕ} (Sx : Fin m → Bool) (xl xh : Fin m → O)
    (Low : ℕ → Bool) (vl vh : ℕ → O) :
    push m (fun t => if Sx t = true then xl t else xh t) (combineLH Low vl vh) =
      combineLH (pushBool m Sx Low) (push m xl vl) (push m xh vh) := by
  funext i
  by_cases h : i < m
  · simp [push, combineLH, pushBool, h]
  · simp [push, combineLH, pushBool, h]

/-- Push a parameter-only guard `g` (independent of bound variables) into a `sigma` prefix. -/
theorem sigma_guard_const (hR : presents (· ≤ level) false rows) :
    ∀ (blocks : List ℕ) (n : ℕ) (g p : Mx), g.inScope n → p.inScope (blocks.sum + n) →
      (∃ q : Mx, q.inScope (blocks.sum + n) ∧
        ∀ (bound : O), 0 < bound → ∀ v : ℕ → O,
          sigma rows (· ≤ level) false bound q blocks v ↔
            (evN rows level g v ∧ sigma rows (· ≤ level) false bound p blocks v)) ∧
      (∃ q : Mx, q.inScope (blocks.sum + n) ∧
        ∀ (bound : O), 0 < bound → ∀ v : ℕ → O,
          sigma rows (· ≤ level) false bound q blocks v ↔
            (evN rows level g v ∨ sigma rows (· ≤ level) false bound p blocks v))
  | [], n, g, p, hg, hp =>
      ⟨⟨.conj g p, ⟨by simpa using hg, hp⟩, fun _ _ _ => Iff.rfl⟩,
       ⟨.neg (.conj (.neg g) (.neg p)), ⟨by change g.inScope ([].sum + n); simpa using hg, hp⟩, fun _ _ v => by
          change ¬ (¬ evN rows level g v ∧ ¬ evN rows level p v) ↔ _
          tauto⟩⟩
  | m :: rest, n, g, p, hg, hp => by
      let g' : Mx := renameMx (fun i => m + i) g
      have hg' : g'.inScope (m + n) := renameMx_scope (fun i hi => by omega) g hg
      have hp' : p.inScope (rest.sum + (m + n)) := by
        have e : rest.sum + (m + n) = (m :: rest).sum + n := by simp; omega
        rw [e]; exact hp
      obtain ⟨⟨qAnd, hqAndS, hqAnd⟩, ⟨qOr, hqOrS, hqOr⟩⟩ :=
        sigma_guard_const hR rest (m + n) (.neg g') p hg' hp'
      have eSum : rest.sum + (m + n) = (m :: rest).sum + n := by simp; omega
      have hge : ∀ (x : Fin m → O) (v : ℕ → O),
          evN rows level g' (push m x v) ↔ evN rows level g v := fun x v => by
        rw [evN_renameMx]
        exact eval_congrN_eq hR g hg (fun i _ => by simp [push, show ¬ (m + i < m) by omega])
      constructor
      · refine ⟨qOr, by rwa [← eSum], fun bound hb v => ?_⟩
        constructor
        · rintro ⟨x, hx, hnot⟩
          change ¬ sigma rows (· ≤ level) false bound qOr rest (push m x v) at hnot
          rw [hqOr bound hb] at hnot
          have hg_p : evN rows level g' (push m x v) :=
            Classical.byContradiction fun h => hnot (Or.inl h)
          have hnp : ¬ sigma rows (· ≤ level) false bound p rest (push m x v) :=
            fun h => hnot (Or.inr h)
          exact ⟨(hge x v).1 hg_p, ⟨x, hx, hnp⟩⟩
        · rintro ⟨hgv, ⟨x, hx, hnp⟩⟩
          refine ⟨x, hx, fun h => ?_⟩
          change sigma rows (· ≤ level) false bound qOr rest (push m x v) at h
          rw [hqOr bound hb] at h
          rcases h with hng | hp'
          · exact hng ((hge x v).2 hgv)
          · exact hnp hp'
      · refine ⟨qAnd, by rwa [← eSum], fun bound hb v => ?_⟩
        constructor
        · rintro ⟨x, hx, hnot⟩
          change ¬ sigma rows (· ≤ level) false bound qAnd rest (push m x v) at hnot
          rw [hqAnd bound hb] at hnot
          by_cases hgv : evN rows level g v
          · exact Or.inl hgv
          · refine Or.inr ⟨x, hx, fun hp' => hnot ⟨(hge x v).not.2 hgv, hp'⟩⟩
        · rintro (hgv | ⟨x, hx, hnp⟩)
          · refine ⟨fun _ => 0, fun _ => hb, fun h => ?_⟩
            change sigma rows (· ≤ level) false bound qAnd rest (push m (fun _ => 0) v) at h
            rw [hqAnd bound hb] at h
            exact h.1 ((hge _ v).2 hgv)
          · refine ⟨x, hx, fun h => ?_⟩
            change sigma rows (· ≤ level) false bound qAnd rest (push m x v) at h
            rw [hqAnd bound hb] at h
            exact hnp h.2

/-- **Feferman–Vaught decomposition across a hard wall `H`.**
For any pure `R_level` presentation, any hard wall `H`, any `ShiftBelowN` up to `β`,
any `blocks`, `n`, `p`, and `Low : ℕ → Bool`, there is a finite list of triples `(L, bs, q)`
(independent of `γ`, `vl`, `vh`) such that `bs.length = blocks.length`, `q` is in scope, and
`sigma (H + γ) p blocks (combineLH Low vl (H + vh)) ↔ ∃ (L, bs, q) ∈ items, L vl ∧ sigma γ q bs (snocZero n vh)`
whenever `0 < vh i < β` for every `i < n` with `Low i = false`. -/
theorem feferman_vaught_shift (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H β : O} (hH : Wall (rows 1) H) (hS : ShiftBelowN rows level H β) :
    ∀ (blocks : List ℕ) (n : ℕ) (p : Mx), p.inScope (blocks.sum + n) →
      ∀ (Low : ℕ → Bool),
      ∃ (items : List (((ℕ → O) → Prop) × List ℕ × Mx)),
        (∀ it ∈ items, it.2.1.length = blocks.length ∧ it.2.2.inScope (it.2.1.sum + (n + 1))) ∧
        ∀ (γ : O), 0 < γ → γ ≤ β → ∀ (vl vh : ℕ → O),
          (∀ i < n, Low i = true → vl i ≤ H) →
          (∀ i < n, Low i = false → 0 < vh i ∧ vh i < β) →
          (sigma rows (· ≤ level) false (H + γ) p blocks (combineLH Low vl (fun i => H + vh i)) ↔
           ∃ it ∈ items, it.1 vl ∧ sigma rows (· ≤ level) false γ it.2.2 it.2.1 (snocZero n vh))
  | [], n, p, hs, Low => by
      let D : Set (ℕ → O) := {w | ∀ i < n, Low i = false → 0 < w i ∧ w i < β}
      let mkPred : TblN level n → (ℕ → O) → Prop := fun T vl => tblN rows level n vl = T
      let mkMat : TblN level n → Mx := fun T =>
        if hT : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ H) ∧ tblN rows level n vl₀ = T then
          let vl₀ := Classical.choose hT
          have hvl₀ : ∀ i < n, Low i = true → vl₀ i ≤ H := (Classical.choose_spec hT).1
          let Θ : (ℕ → O) → Prop := fun w => evN rows level p (combineLH Low vl₀ (fun i => H + w i))
          have hinv : ∀ u ∈ D, ∀ w ∈ D, SameTypeN rows level (n + 1) u w → (Θ u ↔ Θ w) := by
            intro u hu w hw hTy
            apply eval_congrN hR p n _ _ (by simpa using hs)
            refine sameTypeN_shift hR hl hH hS (w := u) (w' := w) (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_
            · intro i hi
              by_cases hL : Low i = true
              · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL], fun h => absurd hL h⟩
              · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
            · intro i _ j _ hLi hLj; simp [combineLH, hLi, hLj]
            · intro i hi hLi; exact hu i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi hLi; exact hw i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi j hj _ _; exact hTy i (by omega) j (by omega)
          Classical.choose (definableN (rows := rows) (level := level) (Nat.succ_pos n) D Θ hinv)
        else ffN
      let items : List (((ℕ → O) → Prop) × List ℕ × Mx) :=
        (Finset.univ : Finset (TblN level n)).toList.map fun T => (mkPred T, [], mkMat T)
      refine ⟨items, ?_, ?_⟩
      · intro it hit
        obtain ⟨T, _, rfl⟩ := List.mem_map.1 hit
        refine ⟨rfl, ?_⟩
        by_cases hT : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ H) ∧ tblN rows level n vl₀ = T
        · have hvl₀ : ∀ i < n, Low i = true → Classical.choose hT i ≤ H := (Classical.choose_spec hT).1
          have hinv : ∀ u ∈ D, ∀ w ∈ D, SameTypeN rows level (n + 1) u w →
              (evN rows level p (combineLH Low (Classical.choose hT) (fun i => H + u i)) ↔
               evN rows level p (combineLH Low (Classical.choose hT) (fun i => H + w i))) := by
            intro u hu w hw hTy
            apply eval_congrN hR p n _ _ (by simpa using hs)
            refine sameTypeN_shift hR hl hH hS (w := u) (w' := w) (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_
            · intro i hi
              by_cases hL : Low i = true
              · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL], fun h => absurd hL h⟩
              · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
            · intro i _ j _ hLi hLj; simp [combineLH, hLi, hLj]
            · intro i hi hLi; exact hu i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi hLi; exact hw i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi j hj _ _; exact hTy i (by omega) j (by omega)
          simp only [mkMat, dif_pos hT]
          have hspec := Classical.choose_spec (definableN (rows := rows) (level := level)
            (Nat.succ_pos n) D
            (fun w => evN rows level p (combineLH Low (Classical.choose hT) (fun i => H + w i))) hinv)
          simpa using hspec.1
        · simp only [mkMat, dif_neg hT, ffN, ttN, OriginalProblems.Patterns.Matrix.inScope]
          exact ⟨by simp, by simp⟩
      · intro γ _ _ vl vh hvl hvh
        have hDvh : snocZero n vh ∈ D := fun i hi hF => by
          simpa [snocZero, hi] using hvh i hi hF
        have hT_ex : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ H) ∧
            tblN rows level n vl₀ = tblN rows level n vl := ⟨vl, hvl, rfl⟩
        have hmat_eq : ∀ (vl₀ : ℕ → O), (∀ i < n, Low i = true → vl₀ i ≤ H) →
            tblN rows level n vl₀ = tblN rows level n vl →
            (evN rows level p (combineLH Low vl₀ (fun i => H + snocZero n vh i)) ↔
             evN rows level p (combineLH Low vl (fun i => H + vh i))) := by
          intro vl₀ hvl₀ htbl
          have hST := sameTypeN_of_tbl htbl
          apply eval_congrN hR p n _ _ (by simpa using hs)
          refine sameTypeN_shift hR hl hH hS (w := snocZero n vh) (w' := vh) (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_
          · intro i hi
            by_cases hL : Low i = true
            · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL, hvl i hi hL],
                     fun h => absurd hL h⟩
            · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
          · intro i hi j hj hLi hLj
            simpa [combineLH, hLi, hLj] using hST i hi j hj
          · intro i hi hLi
            have hF : Low i = false := Bool.eq_false_iff.2 hLi
            simpa [snocZero, hi] using hvh i hi hF
          · intro i hi hLi; exact hvh i hi (Bool.eq_false_iff.2 hLi)
          · intro i hi j hj _ _; simp [snocZero, hi, hj]
        have hinv_ex : ∀ (hT : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ H) ∧ tblN rows level n vl₀ = tblN rows level n vl),
            ∀ u ∈ D, ∀ w ∈ D, SameTypeN rows level (n + 1) u w →
              (evN rows level p (combineLH Low (Classical.choose hT) (fun i => H + u i)) ↔
               evN rows level p (combineLH Low (Classical.choose hT) (fun i => H + w i))) := by
          intro hT u hu w hw hTy
          have hvl₀ := (Classical.choose_spec hT).1
          apply eval_congrN hR p n _ _ (by simpa using hs)
          refine sameTypeN_shift hR hl hH hS (w := u) (w' := w) (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_
          · intro i hi
            by_cases hL : Low i = true
            · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL], fun h => absurd hL h⟩
            · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
          · intro i _ j _ hLi hLj; simp [combineLH, hLi, hLj]
          · intro i hi hLi; exact hu i hi (Bool.eq_false_iff.2 hLi)
          · intro i hi hLi; exact hw i hi (Bool.eq_false_iff.2 hLi)
          · intro i hi j hj _ _; exact hTy i (by omega) j (by omega)
        constructor
        · intro hev
          let T := tblN rows level n vl
          refine ⟨(mkPred T, [], mkMat T),
            List.mem_map.2 ⟨T, Finset.mem_toList.2 (Finset.mem_univ T), rfl⟩, rfl, ?_⟩
          simp only [mkMat, sigma]
          rw [dif_pos hT_ex]
          have hspec := Classical.choose_spec (definableN (rows := rows) (level := level)
            (Nat.succ_pos n) D
            (fun w => evN rows level p (combineLH Low (Classical.choose hT_ex) (fun i => H + w i)))
            (hinv_ex hT_ex))
          exact (hspec.2 _ hDvh).2 ((hmat_eq _ (Classical.choose_spec hT_ex).1 (Classical.choose_spec hT_ex).2).2 hev)
        · rintro ⟨it, hit, hpred, hev⟩
          obtain ⟨T, _, rfl⟩ := List.mem_map.1 hit
          change tblN rows level n vl = T at hpred
          subst hpred
          simp only [mkMat, sigma] at hev
          rw [dif_pos hT_ex] at hev
          have hspec := Classical.choose_spec (definableN (rows := rows) (level := level)
            (Nat.succ_pos n) D
            (fun w => evN rows level p (combineLH Low (Classical.choose hT_ex) (fun i => H + w i)))
            (hinv_ex hT_ex))
          exact (hmat_eq _ (Classical.choose_spec hT_ex).1 (Classical.choose_spec hT_ex).2).1 ((hspec.2 _ hDvh).1 hev)
  | m :: rest, n, p, hs, Low => by
      have hs' : p.inScope (rest.sum + (m + n)) := by
        have e : rest.sum + (m + n) = (m :: rest).sum + n := by simp; omega
        rw [e]; exact hs
      let ih_fn : ∀ (Sx : Fin m → Bool),
          {items : List (((ℕ → O) → Prop) × List ℕ × Mx) //
            (∀ it ∈ items, it.2.1.length = rest.length ∧ it.2.2.inScope (it.2.1.sum + (m + n + 1))) ∧
            ∀ (γ : O), 0 < γ → γ ≤ β → ∀ (vl vh : ℕ → O),
              (∀ i < m + n, pushBool m Sx Low i = true → vl i ≤ H) →
              (∀ i < m + n, pushBool m Sx Low i = false → 0 < vh i ∧ vh i < β) →
              (sigma rows (· ≤ level) false (H + γ) p rest
                  (combineLH (pushBool m Sx Low) vl (fun i => H + vh i)) ↔
               ∃ it ∈ items, it.1 vl ∧ sigma rows (· ≤ level) false γ it.2.2 it.2.1 (snocZero (m + n) vh))} :=
        fun Sx =>
          let ex := feferman_vaught_shift hR hl hH hS rest (m + n) p hs' (pushBool m Sx Low)
          ⟨Classical.choose ex, Classical.choose_spec ex⟩
      let mkBranch : ∀ (Sx : Fin m → Bool),
          Finset (Fin (ih_fn Sx).1.length) → ((ℕ → O) → Prop) × List ℕ × Mx :=
        fun Sx S =>
          let sub : List (List ℕ × Mx) := S.toList.map fun j => ((ih_fn Sx).1.get j).2
          have hsub : ∀ it ∈ sub, it.1.length = rest.length ∧ it.2.inScope (it.1.sum + (m + n + 1)) := by
            intro it hit
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 hit
            exact (ih_fn Sx).2.1 _ (List.get_mem _ j)
          let hd := sigma_disj_list hR (Nat.succ_pos (m + n)) sub hsub
          let bs' := Classical.choose hd
          let q' := Classical.choose (Classical.choose_spec hd)
          have hq'S : q'.inScope (bs'.sum + (m + n + 1)) :=
            (Classical.choose_spec (Classical.choose_spec hd)).2.1
          let gpos : Mx := conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)
          have hgS : gpos.inScope (m + n + 1) := by
            apply conjLN_scope (Nat.succ_pos (m + n))
            intro x hx
            obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
            by_cases hF : Sx t = false
            · simp [hF, OriginalProblems.Patterns.Matrix.inScope]; omega
            · simp [hF, ttN, OriginalProblems.Patterns.Matrix.inScope]
          let hgd := sigma_guard_const hR bs' (m + n + 1) (.neg gpos) q' hgS hq'S
          let q'' := Classical.choose hgd.2
          let Lpred : (ℕ → O) → Prop := fun vl =>
            ∃ xl : Fin m → O, (∀ t, Sx t = true → xl t ≤ H) ∧
              ∀ j : Fin (ih_fn Sx).1.length, (((ih_fn Sx).1.get j).1 (push m xl vl) ↔ j ∈ S)
          (Lpred, m :: bs', q'')
      let items : List (((ℕ → O) → Prop) × List ℕ × Mx) :=
        (Finset.univ : Finset (Fin m → Bool)).toList.flatMap fun Sx =>
          (Finset.univ : Finset (Finset (Fin (ih_fn Sx).1.length))).toList.map fun S =>
            mkBranch Sx S
      have hgpos_eval : ∀ (Sx : Fin m → Bool) (xh : Fin m → O) (vh : ℕ → O),
          evN rows level (conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN))
            (snocZero (m + n) (push m xh vh)) ↔
          ∀ t : Fin m, Sx t = false → 0 < xh t := by
        intro Sx xh vh
        rw [evN_conjL]
        constructor
        · intro h t hF
          have hmem : (if Sx t = false then OriginalProblems.Patterns.Matrix.neg (.eqn t.val (m + n)) else ttN) ∈
              (List.finRange m).map (fun t => if Sx t = false then .neg (.eqn t.val (m + n)) else ttN) :=
            List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩
          have ht := h _ hmem
          simp only [hF, if_true, evN, OriginalProblems.Patterns.Matrix.eval, snocZero,
            show t.val < m + n by omega, show ¬ (m + n < m + n) by omega, push, t.isLt,
            ↓reduceDIte, if_false] at ht
          exact lt_of_le_of_ne zero_le (Ne.symm ht)
        · intro h x hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
          by_cases hF : Sx t = false
          · simp only [hF, if_true, evN, OriginalProblems.Patterns.Matrix.eval, snocZero,
              show t.val < m + n by omega, show ¬ (m + n < m + n) by omega, push, t.isLt,
              ↓reduceDIte, if_false]
            exact ne_of_gt (h t hF)
          · simp only [hF, if_false]; exact evN_tt _
      refine ⟨items, ?_, ?_⟩
      · intro it hit
        obtain ⟨Sx, _, h2⟩ := List.mem_flatMap.1 hit
        obtain ⟨S, _, rfl⟩ := List.mem_map.1 h2
        dsimp only [mkBranch]
        let sub : List (List ℕ × Mx) := S.toList.map fun j => ((ih_fn Sx).1.get j).2
        have hsub : ∀ it ∈ sub, it.1.length = rest.length ∧ it.2.inScope (it.1.sum + (m + n + 1)) := by
          intro it hit
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 hit
          exact (ih_fn Sx).2.1 _ (List.get_mem _ j)
        let hd := sigma_disj_list hR (Nat.succ_pos (m + n)) sub hsub
        have hbs_len := (Classical.choose_spec (Classical.choose_spec hd)).1
        have hq'S := (Classical.choose_spec (Classical.choose_spec hd)).2.1
        have hgS : (conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)).inScope (m + n + 1) := by
          apply conjLN_scope (Nat.succ_pos (m + n))
          intro x hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
          by_cases hF : Sx t = false
          · simp [hF, OriginalProblems.Patterns.Matrix.inScope]; omega
          · simp [hF, ttN, OriginalProblems.Patterns.Matrix.inScope]
        let hgd := sigma_guard_const hR (Classical.choose hd) (m + n + 1)
          (.neg (conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)))
          (Classical.choose (Classical.choose_spec hd)) hgS hq'S
        refine ⟨?_, ?_⟩
        · change (Classical.choose hd).length + 1 = rest.length + 1
          rw [hbs_len]
        · have hqS := (Classical.choose_spec hgd.2).1
          have e : (Classical.choose hd).sum + (m + n + 1) = (m :: Classical.choose hd).sum + (n + 1) := by
            simp; omega
          change (Classical.choose hgd.2).inScope ((m :: Classical.choose hd).sum + (n + 1))
          rw [← e]
          exact hqS
      · intro γ hγpos hγle vl vh hvl hvh
        have hbranch_iff : ∀ (Sx : Fin m → Bool) (S : Finset (Fin (ih_fn Sx).1.length))
            (xh : Fin m → O),
            (¬ sigma rows (· ≤ level) false γ (mkBranch Sx S).2.2 (mkBranch Sx S).2.1.tail
                (push m xh (snocZero n vh)) ↔
             ((∀ t : Fin m, Sx t = false → 0 < xh t) ∧
              ∀ j ∈ S, ¬ sigma rows (· ≤ level) false γ
                ((ih_fn Sx).1.get j).2.2 ((ih_fn Sx).1.get j).2.1 (snocZero (m + n) (push m xh vh)))) := by
          intro Sx S xh
          dsimp only [mkBranch, List.tail_cons]
          let sub : List (List ℕ × Mx) := S.toList.map fun j => ((ih_fn Sx).1.get j).2
          have hsub : ∀ it ∈ sub, it.1.length = rest.length ∧ it.2.inScope (it.1.sum + (m + n + 1)) := by
            intro it hit
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 hit
            exact (ih_fn Sx).2.1 _ (List.get_mem _ j)
          let hd := sigma_disj_list hR (Nat.succ_pos (m + n)) sub hsub
          let bs' := Classical.choose hd
          let q' := Classical.choose (Classical.choose_spec hd)
          have hq'S := (Classical.choose_spec (Classical.choose_spec hd)).2.1
          have hq'_iff := (Classical.choose_spec (Classical.choose_spec hd)).2.2
          let gpos : Mx := conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)
          have hgS : gpos.inScope (m + n + 1) := by
            apply conjLN_scope (Nat.succ_pos (m + n))
            intro x hx
            obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
            by_cases hF : Sx t = false
            · simp [hF, OriginalProblems.Patterns.Matrix.inScope]; omega
            · simp [hF, ttN, OriginalProblems.Patterns.Matrix.inScope]
          let hgd := sigma_guard_const hR bs' (m + n + 1) (.neg gpos) q' hgS hq'S
          have hq''_iff := (Classical.choose_spec hgd.2).2
          have hq''S := (Classical.choose_spec hgd.2).1
          rw [sigma_congr_scope hR bs' (m + n + 1) _ hq''S _ _ (push_snocZero xh vh)]
          rw [hq''_iff γ hγpos (snocZero (m + n) (push m xh vh))]
          change ¬ (¬ evN rows level gpos (snocZero (m + n) (push m xh vh)) ∨
              sigma rows (· ≤ level) false γ q' bs' (snocZero (m + n) (push m xh vh))) ↔ _
          rw [not_or, not_not, hgpos_eval Sx xh vh, ← hq'_iff γ hγpos]
          constructor
          · rintro ⟨hg, hns⟩
            exact ⟨hg, fun j hj hs => hns ⟨_, List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩, hs⟩⟩
          · rintro ⟨hg, hns⟩
            refine ⟨hg, ?_⟩
            rintro ⟨it, hit, hs⟩
            obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hit
            exact hns j (Finset.mem_toList.1 hj) hs
        constructor
        · rintro ⟨x, hx, hnot⟩
          let Sx : Fin m → Bool := fun t => decide (x t ≤ H)
          let xl : Fin m → O := fun t => if Sx t = true then x t else 0
          let xh : Fin m → O := fun t => if Sx t = true then 0 else x t - H
          have hxl_le : ∀ t, Sx t = true → xl t ≤ H := fun t ht => by
            simp only [xl, ht, if_true]
            exact of_decide_eq_true ht
          have hxh_pos : ∀ t, Sx t = false → 0 < xh t := fun t ht => by
            have hlt : H < x t := not_le.1 (of_decide_eq_false ht)
            simp only [xh, ht, Bool.false_eq_true, if_false]
            exact lt_of_le_of_ne zero_le fun heq => by
              have hrec : H + (x t - H) = x t := Ordinal.add_sub_cancel_of_le hlt.le
              rw [← heq, add_zero] at hrec
              exact ne_of_lt hlt hrec
          have hxh_lt_γ : ∀ t, xh t < γ := fun t => by
            by_cases ht : Sx t = true
            · simp [xh, ht, hγpos]
            · have hF : Sx t = false := Bool.eq_false_iff.2 ht
              have hle : H ≤ x t := (not_le.1 (of_decide_eq_false hF)).le
              simp only [xh, hF, Bool.false_eq_true, if_false]
              exact sub_lt_of_lt_add_N hle (hx t)
          have hpush_eq : push m x (combineLH Low vl (fun i => H + vh i)) =
              combineLH (pushBool m Sx Low) (push m xl vl) (fun i => H + push m xh vh i) := by
            have heq_x : x = fun t => if Sx t = true then xl t else H + xh t := by
              funext t
              by_cases ht : Sx t = true
              · simp [xl, ht]
              · have hF : Sx t = false := Bool.eq_false_iff.2 ht
                have hle : H ≤ x t := (not_le.1 (of_decide_eq_false hF)).le
                simp [xh, hF, Ordinal.add_sub_cancel_of_le hle]
            calc push m x (combineLH Low vl (fun i => H + vh i))
                = push m (fun t => if Sx t = true then xl t else H + xh t)
                    (combineLH Low vl (fun i => H + vh i)) := by rw [← heq_x]
              _ = combineLH (pushBool m Sx Low) (push m xl vl) (push m (fun t => H + xh t) (fun i => H + vh i)) :=
                    push_combineLH Sx xl (fun t => H + xh t) Low vl (fun i => H + vh i)
              _ = combineLH (pushBool m Sx Low) (push m xl vl) (fun i => H + push m xh vh i) := by
                    congr 1; funext i; by_cases hi : i < m <;> simp [push, hi]
          have hvl' : ∀ i < m + n, pushBool m Sx Low i = true → push m xl vl i ≤ H := fun i hi hT => by
            by_cases hm : i < m
            · simp only [pushBool, hm, ↓reduceDIte] at hT
              simp only [push, hm, ↓reduceDIte]; exact hxl_le ⟨i, hm⟩ hT
            · simp only [pushBool, hm, ↓reduceDIte] at hT
              simp only [push, hm, ↓reduceDIte]; exact hvl (i - m) (by omega) hT
          have hvh' : ∀ i < m + n, pushBool m Sx Low i = false → 0 < push m xh vh i ∧ push m xh vh i < β := by
            intro i hi hF
            by_cases hm : i < m
            · simp only [pushBool, hm, ↓reduceDIte] at hF
              simp only [push, hm, ↓reduceDIte]
              exact ⟨hxh_pos ⟨i, hm⟩ hF, (hxh_lt_γ ⟨i, hm⟩).trans_le hγle⟩
            · simp only [pushBool, hm, ↓reduceDIte] at hF
              simp only [push, hm, ↓reduceDIte]; exact hvh (i - m) (by omega) hF
          change ¬ sigma rows (· ≤ level) false (H + γ) p rest
              (push m x (combineLH Low vl (fun i => H + vh i))) at hnot
          rw [hpush_eq, (ih_fn Sx).2.2 γ hγpos hγle _ _ hvl' hvh'] at hnot
          let S : Finset (Fin (ih_fn Sx).1.length) :=
            Finset.univ.filter fun j => ((ih_fn Sx).1.get j).1 (push m xl vl)
          refine ⟨mkBranch Sx S,
            List.mem_flatMap.2 ⟨Sx, Finset.mem_toList.2 (Finset.mem_univ Sx),
              List.mem_map.2 ⟨S, Finset.mem_toList.2 (Finset.mem_univ S), rfl⟩⟩,
            ⟨xl, hxl_le, fun j => by simp [S]⟩,
            ⟨xh, hxh_lt_γ, ?_⟩⟩
          change ¬ sigma rows (· ≤ level) false γ (mkBranch Sx S).2.2 (mkBranch Sx S).2.1.tail
              (push m xh (snocZero n vh))
          rw [hbranch_iff Sx S xh]
          refine ⟨hxh_pos, fun j hj hs => hnot ?_⟩
          exact ⟨(ih_fn Sx).1.get j, List.get_mem _ j, (Finset.mem_filter.1 hj).2, hs⟩
        · rintro ⟨it, hit, hL_it, hsig_it⟩
          obtain ⟨Sx, _, h2⟩ := List.mem_flatMap.1 hit
          obtain ⟨S, _, rfl⟩ := List.mem_map.1 h2
          obtain ⟨xl, hxl_le, hS_iff⟩ := hL_it
          obtain ⟨xh, hxh_lt_γ, hnot⟩ := hsig_it
          change ¬ sigma rows (· ≤ level) false γ (mkBranch Sx S).2.2 (mkBranch Sx S).2.1.tail
              (push m xh (snocZero n vh)) at hnot
          rw [hbranch_iff Sx S xh] at hnot
          obtain ⟨hxh_pos, hns⟩ := hnot
          let x : Fin m → O := fun t => if Sx t = true then xl t else H + xh t
          have hx_lt : ∀ t, x t < H + γ := fun t => by
            by_cases ht : Sx t = true
            · simp only [x, ht, if_true]
              exact (hxl_le t ht).trans_lt (lt_add_pos_N H hγpos)
            · simp only [x, ht, if_false]
              exact (add_lt_add_iff_left H).2 (hxh_lt_γ t)
          have hvl' : ∀ i < m + n, pushBool m Sx Low i = true → push m xl vl i ≤ H := fun i hi hT => by
            by_cases hm : i < m
            · simp only [pushBool, hm, ↓reduceDIte] at hT
              simp only [push, hm, ↓reduceDIte]; exact hxl_le ⟨i, hm⟩ hT
            · simp only [pushBool, hm, ↓reduceDIte] at hT
              simp only [push, hm, ↓reduceDIte]; exact hvl (i - m) (by omega) hT
          have hvh' : ∀ i < m + n, pushBool m Sx Low i = false → 0 < push m xh vh i ∧ push m xh vh i < β := by
            intro i hi hF
            by_cases hm : i < m
            · simp only [pushBool, hm, ↓reduceDIte] at hF
              simp only [push, hm, ↓reduceDIte]
              exact ⟨hxh_pos ⟨i, hm⟩ hF, (hxh_lt_γ ⟨i, hm⟩).trans_le hγle⟩
            · simp only [pushBool, hm, ↓reduceDIte] at hF
              simp only [push, hm, ↓reduceDIte]; exact hvh (i - m) (by omega) hF
          have hpush_eq : push m x (combineLH Low vl (fun i => H + vh i)) =
              combineLH (pushBool m Sx Low) (push m xl vl) (fun i => H + push m xh vh i) := by
            calc push m x (combineLH Low vl (fun i => H + vh i))
                = combineLH (pushBool m Sx Low) (push m xl vl)
                    (push m (fun t => H + xh t) (fun i => H + vh i)) :=
                    push_combineLH Sx xl (fun t => H + xh t) Low vl (fun i => H + vh i)
              _ = combineLH (pushBool m Sx Low) (push m xl vl) (fun i => H + push m xh vh i) := by
                    congr 1; funext i; by_cases hi : i < m <;> simp [push, hi]
          refine ⟨x, hx_lt, ?_⟩
          change ¬ sigma rows (· ≤ level) false (H + γ) p rest
              (push m x (combineLH Low vl (fun i => H + vh i)))
          rw [hpush_eq, (ih_fn Sx).2.2 γ hγpos hγle _ _ hvl' hvh']
          rintro ⟨it', hit', hL', hs'⟩
          obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hit'
          exact hns j ((hS_iff j).1 hL') hs'

end ShiftProof

/-! ### 4b. Lower, Lift, and the General All-Row Hard-Wall Shift Theorem (`shift_iff_N`) -/

section ShiftMain

variable {rows : Rows} {level : ℕ}

def snocH (n : ℕ) (H : O) (v : ℕ → O) (i : ℕ) : O :=
  if i < n then v i else H

theorem push_snocH {m n : ℕ} (H : O) (x : Fin m → O) (v : ℕ → O) :
    ∀ i < m + n + 1, push m x (snocH n H v) i = snocH (m + n) H (push m x v) i := by
  intro i hi
  by_cases h : i < m
  · simp [push, snocH, h, show i < m + n by omega]
  · by_cases h2 : i < m + n
    · simp [push, snocH, h, h2, show i - m < n by omega]
    · simp [push, snocH, h, h2, show ¬ (i - m < n) by omega]

/-- Relativization of a `blocks`-prefix `sigma` formula to `[H, H + β)` with `H` as extra parameter. -/
theorem relativize_ge_H (hR : presents (· ≤ level) false rows)
    {H β : O} (hS : ShiftBelowN rows level H β) :
    ∀ (blocks : List ℕ) (n : ℕ) (χ : Mx), χ.inScope (blocks.sum + n) →
      ∃ q : Mx, q.inScope (blocks.sum + (n + 1)) ∧
        ∀ (γ : O), 0 < γ → γ ≤ β → ∀ (u : ℕ → O),
          (∀ i < n, u i < β) →
          (sigma rows (· ≤ level) false γ χ blocks u ↔
           sigma rows (· ≤ level) false (H + γ) q blocks (snocH n H (fun i => H + u i)))
  | [], n, χ, hs => by
      let D : Set (ℕ → O) := {E | ∀ i < n, H ≤ E i ∧ E i < H + β}
      let Θ : (ℕ → O) → Prop := fun E => evN rows level χ (fun i => E i - H)
      have hinv : ∀ E ∈ D, ∀ E' ∈ D, SameTypeN rows level (n + 1) E E' → (Θ E ↔ Θ E') := by
        intro E hE E' hE' hT
        apply eval_congrN hR χ n _ _ (by simpa using hs)
        exact sameTypeN_unshift hR hS hE hE' (hT.mono (by omega))
      obtain ⟨q, hqS, hq⟩ := definableN (rows := rows) (level := level) (Nat.succ_pos n) D Θ hinv
      refine ⟨q, by simpa using hqS, fun γ _ _ u hu => ?_⟩
      have hmem : snocH n H (fun i => H + u i) ∈ D := fun i hi => by
        simp only [snocH, hi, if_true]
        exact ⟨le_self_add, (add_lt_add_iff_left H).2 (hu i hi)⟩
      change evN rows level χ u ↔ evN rows level q (snocH n H (fun i => H + u i))
      rw [hq _ hmem]
      apply eval_congrN_eq hR χ (by simpa using hs)
      intro i hi
      simp [snocH, hi]
  | m :: rest, n, χ, hs => by
      have hs' : χ.inScope (rest.sum + (m + n)) := by
        have e : rest.sum + (m + n) = (m :: rest).sum + n := by simp; omega
        rw [e]; exact hs
      obtain ⟨q', hq'S, hq'⟩ := relativize_ge_H hR hS rest (m + n) χ hs'
      let gpos : Mx := conjLN ((List.finRange m).map fun t => .le (m + n) t.val)
      have hgS : gpos.inScope (m + n + 1) := by
        apply conjLN_scope (Nat.succ_pos (m + n))
        intro x hx
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
        exact ⟨by omega, by omega⟩
      have hgd := sigma_guard_const hR rest (m + n + 1) (.neg gpos) q' hgS hq'S
      obtain ⟨q, hqS, hq_iff⟩ := hgd.2
      have hge_eval : ∀ (x : Fin m → O) (v : ℕ → O),
          evN rows level gpos (snocH (m + n) H (push m x v)) ↔ ∀ t : Fin m, H ≤ x t := by
        intro x v
        rw [evN_conjL]
        constructor
        · intro h t
          have ht := h _ (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
          simpa [evN, OriginalProblems.Patterns.Matrix.eval, snocH,
            show t.val < m + n by omega, show ¬ (m + n < m + n) by omega, push, t.isLt] using ht
        · intro h y hy
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hy
          simpa [evN, OriginalProblems.Patterns.Matrix.eval, snocH,
            show t.val < m + n by omega, show ¬ (m + n < m + n) by omega, push, t.isLt] using h t
      refine ⟨q, ?_, fun γ hγpos hγβ u hu => ?_⟩
      · have e : rest.sum + (m + n + 1) = (m :: rest).sum + (n + 1) := by simp; omega
        rwa [← e]
      · constructor
        · rintro ⟨X, hX, hnot⟩
          refine ⟨fun t => H + X t, fun t => (add_lt_add_iff_left H).2 (hX t), ?_⟩
          change ¬ sigma rows (· ≤ level) false (H + γ) q rest
              (push m (fun t => H + X t) (snocH n H (fun i => H + u i)))
          rw [sigma_congr_scope hR rest (m + n + 1) q hqS _ _ (push_snocH H _ _)]
          rw [hq_iff (H + γ) (lt_of_le_of_lt zero_le (lt_add_pos_N H hγpos))]
          have hpush_add : push m (fun t => H + X t) (fun i => H + u i) =
              fun i => H + push m X u i := by
            funext i; by_cases hi : i < m <;> simp [push, hi]
          rintro (hng | hq'v)
          · exact hng ((hge_eval (fun t => H + X t) (fun i => H + u i)).2 fun t => le_self_add)
          · rw [hpush_add] at hq'v
            have hu' : ∀ i < m + n, push m X u i < β := fun i hi => by
              by_cases hm : i < m
              · simp [push, hm]; exact (hX ⟨i, hm⟩).trans_le hγβ
              · simp [push, hm]; exact hu (i - m) (by omega)
            exact hnot ((hq' γ hγpos hγβ (push m X u) hu').2 hq'v)
        · rintro ⟨x, hx, hnot⟩
          change ¬ sigma rows (· ≤ level) false (H + γ) q rest
              (push m x (snocH n H (fun i => H + u i))) at hnot
          rw [sigma_congr_scope hR rest (m + n + 1) q hqS _ _ (push_snocH H _ _)] at hnot
          rw [hq_iff (H + γ) (lt_of_le_of_lt zero_le (lt_add_pos_N H hγpos))] at hnot
          have hxg : ∀ t : Fin m, H ≤ x t :=
            (hge_eval x (fun i => H + u i)).1 (Classical.byContradiction fun h => hnot (Or.inl h))
          have hnq' : ¬ sigma rows (· ≤ level) false (H + γ) q' rest
              (snocH (m + n) H (push m x (fun i => H + u i))) := fun h => hnot (Or.inr h)
          let X : Fin m → O := fun t => x t - H
          have hX_lt : ∀ t : Fin m, X t < γ := fun t => sub_lt_of_lt_add_N (hxg t) (hx t)
          have hpush_add : push m x (fun i => H + u i) = fun i => H + push m X u i := by
            funext i
            by_cases hm : i < m
            · simp [push, hm, X, Ordinal.add_sub_cancel_of_le (hxg ⟨i, hm⟩)]
            · simp [push, hm]
          rw [hpush_add] at hnq'
          have hu' : ∀ i < m + n, push m X u i < β := fun i hi => by
            by_cases hm : i < m
            · simp [push, hm]; exact (hX_lt ⟨i, hm⟩).trans_le hγβ
            · simp [push, hm]; exact hu (i - m) (by omega)
          exact ⟨X, hX_lt, fun h => hnq' ((hq' γ hγpos hγβ (push m X u) hu').1 h)⟩

/-- Lift transfer from `[0, β)` to `[H, H + β)` for any block list `blocks`. -/
theorem lift_blocks_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H β α γ1 γ2 : O} (hH : Wall (rows 1) H) (hS : ShiftBelowN rows level H β)
    (hα : 0 < α) (hαβ : α ≤ β) (h1 : 0 < γ1) (h1β : γ1 ≤ β) (h2 : 0 < γ2) (h2β : γ2 ≤ β)
    {blocks : List ℕ} {n : ℕ}
    (hT : ∀ (bs : List ℕ) (q : Mx), bs.length = blocks.length →
      q.inScope (bs.sum + (n + 1)) → ∀ u : ℕ → O, (∀ i < n + 1, u i < α) →
      sigma rows (· ≤ level) false γ1 q bs u → sigma rows (· ≤ level) false γ2 q bs u)
    (p : Mx) (hs : p.inScope (blocks.sum + n)) (v : ℕ → O) (hv : ∀ i < n, v i < H + α) :
    sigma rows (· ≤ level) false (H + γ1) p blocks v →
    sigma rows (· ≤ level) false (H + γ2) p blocks v := by
  let Low : ℕ → Bool := fun i => decide (v i ≤ H)
  let vl : ℕ → O := fun i => if Low i = true then v i else 0
  let vh : ℕ → O := fun i => if Low i = true then 0 else v i - H
  have hvl : ∀ i < n, Low i = true → vl i ≤ H := fun i _ hT => by
    simp only [vl, hT, if_true]; exact of_decide_eq_true hT
  have hvh : ∀ i < n, Low i = false → 0 < vh i ∧ vh i < β := fun i hi hF => by
    have hlt : H < v i := not_le.1 (of_decide_eq_false hF)
    simp only [vh, hF, Bool.false_eq_true, if_false]
    refine ⟨lt_of_le_of_ne zero_le fun heq => ?_,
      (sub_lt_of_lt_add_N hlt.le (hv i hi)).trans_le hαβ⟩
    have hrec := Ordinal.add_sub_cancel_of_le hlt.le
    rw [← heq, add_zero] at hrec
    exact ne_of_lt hlt hrec
  have hu_lt : ∀ i < n + 1, snocZero n vh i < α := fun i hi => by
    by_cases hin : i < n
    · simp only [snocZero, hin, if_true]
      by_cases hL : Low i = true
      · simp [vh, hL, hα]
      · have hF : Low i = false := Bool.eq_false_iff.2 hL
        have hlt : H < v i := not_le.1 (of_decide_eq_false hF)
        simp only [vh, hF, Bool.false_eq_true, if_false]
        exact sub_lt_of_lt_add_N hlt.le (hv i hin)
    · simp [snocZero, hin, hα]
  have hcomb : ∀ i < n, combineLH Low vl (fun j => H + vh j) i = v i := fun i _ => by
    by_cases hL : Low i = true
    · simp [combineLH, vl, hL]
    · have hF : Low i = false := Bool.eq_false_iff.2 hL
      have hle : H ≤ v i := (not_le.1 (of_decide_eq_false hF)).le
      simp [combineLH, vh, hF, Ordinal.add_sub_cancel_of_le hle]
  have hcomb_eq : ∀ (γ : O),
      sigma rows (· ≤ level) false (H + γ) p blocks v ↔
      sigma rows (· ≤ level) false (H + γ) p blocks (combineLH Low vl (fun j => H + vh j)) :=
    fun γ => sigma_congr_scope hR blocks n p hs _ _ (fun i hi => (hcomb i hi).symm)
  obtain ⟨items, hitems, hfv⟩ := feferman_vaught_shift hR hl hH hS blocks n p hs Low
  intro hsig
  rw [hcomb_eq γ1, hfv γ1 h1 h1β vl vh hvl hvh] at hsig
  rw [hcomb_eq γ2, hfv γ2 h2 h2β vl vh hvl hvh]
  obtain ⟨it, hit, hL, hq⟩ := hsig
  obtain ⟨hlen, hqS⟩ := hitems it hit
  exact ⟨it, hit, hL, hT it.2.1 it.2.2 hlen hqS (snocZero n vh) hu_lt hq⟩

/-- Lower transfer from `[H, H + β)` to `[0, β)` for any block list `blocks`. -/
theorem lower_blocks_N (hR : presents (· ≤ level) false rows)
    {H β α γ1 γ2 : O} (hS : ShiftBelowN rows level H β)
    (hα : 0 < α) (hαβ : α ≤ β) (h1 : 0 < γ1) (h1β : γ1 ≤ β) (h2 : 0 < γ2) (h2β : γ2 ≤ β)
    {blocks : List ℕ} {n : ℕ}
    (hT : ∀ (q : Mx), q.inScope (blocks.sum + (n + 1)) → ∀ w : ℕ → O, (∀ i < n + 1, w i < H + α) →
      sigma rows (· ≤ level) false (H + γ1) q blocks w →
      sigma rows (· ≤ level) false (H + γ2) q blocks w)
    (χ : Mx) (hs : χ.inScope (blocks.sum + n)) (u : ℕ → O) (hu : ∀ i < n, u i < α) :
    sigma rows (· ≤ level) false γ1 χ blocks u →
    sigma rows (· ≤ level) false γ2 χ blocks u := by
  obtain ⟨q, hqS, hq⟩ := relativize_ge_H hR hS blocks n χ hs
  have hw_lt : ∀ i < n + 1, snocH n H (fun j => H + u j) i < H + α := fun i hi => by
    by_cases hin : i < n
    · simp only [snocH, hin, if_true]
      exact (add_lt_add_iff_left H).2 (hu i hin)
    · simp only [snocH, hin, if_false]
      exact lt_add_pos_N H hα
  have huβ : ∀ i < n, u i < β := fun i hi => (hu i hi).trans_le hαβ
  intro hsig
  exact (hq γ2 h2 h2β u huβ).2 (hT q hqS _ hw_lt ((hq γ1 h1 h1β u huβ).1 hsig))

/-- **General all-row hard-wall shift theorem.**
For any `level ≥ 1`, any pure `R_level` presentation `presents (· ≤ level) false rows`,
and any hard wall `H` (`Wall (rows 1) H`):
`∀ k, 1 ≤ k → k ≤ level → ∀ a b, a ≤ b → (rows k (H + a) (H + b) ↔ rows k a b)`.
Generalizes `RnSerialCalibration.shift_iff` from `level = 2` to arbitrary `level : ℕ`. -/
theorem shift_iff_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : Wall (rows 1) H) :
    ∀ β a : O, a ≤ β → ∀ k : ℕ, 1 ≤ k → k ≤ level →
      (rows k (H + a) (H + β) ↔ rows k a β) := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  have hS : ShiftBelowN rows level H β := fun a b hab hb k hk1 hkl => ih b hb a hab k hk1 hkl
  intro a haβ k hk1 hkl
  rcases haβ.lt_or_eq with hlt | rfl
  · rcases eq_zero_or_pos a with rfl | ha0
    · rw [add_zero]
      exact iff_of_false
        (wall_not_rows_N hH hR hl hk1 hkl le_rfl (lt_add_pos_N H hlt))
        (wall_not_rows_N (hardWall_zero_N hR hl) hR hl hk1 hkl le_rfl hlt)
    · have hβ0 : 0 < β := ha0.trans hlt
      rw [hR.2 k hk1 hkl, hR.2 k hk1 hkl]
      refine and_congr (iff_of_true ((add_le_add_iff_left H).2 haβ) haβ) ?_
      constructor
      · intro h blocks hlen n χ hs u hu
        exact ⟨lower_blocks_N hR hS ha0 haβ ha0 haβ hβ0 le_rfl
            (fun q hqS w hw => (h blocks hlen (n + 1) q hqS w hw).1) χ hs u hu,
          lower_blocks_N hR hS ha0 haβ hβ0 le_rfl ha0 haβ
            (fun q hqS w hw => (h blocks hlen (n + 1) q hqS w hw).2) χ hs u hu⟩
      · intro h blocks hlen n p hs v hv
        exact ⟨lift_blocks_N hR hl hH hS ha0 haβ ha0 haβ hβ0 le_rfl
            (fun bs q hbs hqS u hu => (h bs (hbs.trans_le hlen) (n + 1) q hqS u hu).1) p hs v hv,
          lift_blocks_N hR hl hH hS ha0 haβ hβ0 le_rfl ha0 haβ
            (fun bs q hbs hqS u hu => (h bs (hbs.trans_le hlen) (n + 1) q hqS u hu).2) p hs v hv⟩
  · exact iff_of_true (rows_refl_N hR hk1 hkl _) (rows_refl_N hR hk1 hkl _)

/-- `Wall (rows 1)` is closed under ordinal addition for any pure `R_level` presentation (`level ≥ 1`). -/
theorem hardWall_add_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H H' : O} (hH : Wall (rows 1) H) (hH' : Wall (rows 1) H') :
    Wall (rows 1) (H + H') := by
  intro u hu y hy h
  rcases le_or_gt u H with huH | huH
  · exact hH u huH y (le_self_add.trans_lt hy) h
  · have hHy : H ≤ y := le_self_add.trans hy.le
    have hu' : H + (u - H) = u := Ordinal.add_sub_cancel_of_le huH.le
    have hy' : H + (y - H) = y := Ordinal.add_sub_cancel_of_le hHy
    have hab : u - H ≤ y - H := by
      have h1 : H + (u - H) ≤ H + (y - H) := by rw [hu', hy']; exact rows_le_N hR hl h
      exact (add_le_add_iff_left H).1 h1
    have ha : u - H ≤ H' := by
      have h1 : H + (u - H) ≤ H + H' := by rw [hu']; exact hu
      exact (add_le_add_iff_left H).1 h1
    have hb : H' < y - H := by
      have h1 : H + H' < H + (y - H) := by rw [hy']; exact hy
      exact (add_lt_add_iff_left H).1 h1
    rw [← hu', ← hy'] at h
    exact hH' _ ha _ hb ((shift_iff_N hR hl hH (y - H) (u - H) hab 1 le_rfl hl).1 h)

end ShiftMain

/-! ### 5. General `R_n` Component & `κ`-Index Shift Laws -/

section ComponentShiftLaws

variable {rows : Rows} {level : ℕ}

theorem wall_add_iff_of_wall_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : Wall (rows 1) H) (a : O) :
    Wall (rows 1) (H + a) ↔ Wall (rows 1) a := by
  constructor
  · intro hHa u hu y hy h
    have hab : u ≤ y := rows_le_N hR hl h
    have hshift : rows 1 (H + u) (H + y) :=
      (shift_iff_N hR hl hH y u hab 1 le_rfl hl).2 h
    exact hHa (H + u) ((add_le_add_iff_left H).2 hu) (H + y) ((add_lt_add_iff_left H).2 hy) hshift
  · exact hardWall_add_N hR hl hH

theorem rowOneLaws_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    Laws (rows 1) :=
  ⟨rows_refl_N hR (by decide) hl,
   fun h => rows_le_N hR hl h,
   fun h1 h2 => Proofs.N61.presented_row_trans hR hl h1 h2,
   fun h h1 h2 => Proofs.N61.rowOne_between hR hl h1 h2 h⟩

theorem min1_add_iff_of_wall_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H a : O} (hH : Wall (rows 1) H) (ha0 : 0 < a) :
    Min1 (rows 1) (H + a) ↔ Min1 (rows 1) a := by
  constructor
  · intro h u hu hru
    exact h (H + u) ((add_lt_add_iff_left H).2 hu)
      ((shift_iff_N hR hl hH a u hu.le 1 le_rfl hl).2 hru)
  · intro h u hu hru
    rcases le_or_gt u H with huH | huH
    · exact hH u huH (H + a) (lt_add_pos_N H ha0) hru
    · have hu' : H + (u - H) = u := Ordinal.add_sub_cancel_of_le huH.le
      have hlt : u - H < a := (add_lt_add_iff_left H).1 (by rwa [hu'])
      rw [← hu'] at hru
      exact h (u - H) hlt ((shift_iff_N hR hl hH a (u - H) hlt.le 1 le_rfl hl).1 hru)

theorem isLh_add_iff_of_wall_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : Wall (rows 1) H) (κ b : O) :
    IsLh (rows 1) (H + κ) (H + b) ↔ IsLh (rows 1) κ b := by
  constructor
  · intro ⟨hmem, hub⟩
    refine ⟨(shift_iff_N hR hl hH b κ (rows_le_N hR hl hmem |> (add_le_add_iff_left H).1) 1 le_rfl hl).1 hmem,
      fun y hy => ?_⟩
    have hle : κ ≤ y := rows_le_N hR hl hy
    exact (add_le_add_iff_left H).1
      (hub ((shift_iff_N hR hl hH y κ hle 1 le_rfl hl).2 hy))
  · intro ⟨hmem, hub⟩
    refine ⟨(shift_iff_N hR hl hH b κ (rows_le_N hR hl hmem) 1 le_rfl hl).2 hmem,
      fun y hy => ?_⟩
    have hHy : H ≤ y := le_self_add.trans (rows_le_N hR hl hy)
    have hy' : H + (y - H) = y := Ordinal.add_sub_cancel_of_le hHy
    have hle : κ ≤ y - H := (add_le_add_iff_left H).1 (by rw [hy']; exact rows_le_N hR hl hy)
    rw [← hy'] at hy ⊢
    exact (add_le_add_iff_left H).2 (hub ((shift_iff_N hR hl hH (y - H) κ hle 1 le_rfl hl).1 hy))

theorem root_add_of_wall_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H a : O} (hH : Wall (rows 1) H) (ha0 : 0 < a) :
    root (rows 1) (H + a) = H + root (rows 1) a := by
  have L : Laws (rows 1) := rowOneLaws_N hR hl
  have hmem : rows 1 (H + root (rows 1) a) (H + a) :=
    (shift_iff_N hR hl hH a (root (rows 1) a) (rows_le_N hR hl (root_mem L a)) 1 le_rfl hl).2
      (root_mem L a)
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) hmem
  · have hgt : H ≤ root (rows 1) (H + a) := by
      by_contra hlt; push Not at hlt
      exact hH _ hlt.le _ (lt_add_pos_N H ha0) (root_mem L (H + a))
    have hr' : H + (root (rows 1) (H + a) - H) = root (rows 1) (H + a) :=
      Ordinal.add_sub_cancel_of_le hgt
    have hsub_le : root (rows 1) (H + a) - H ≤ a :=
      (add_le_add_iff_left H).1 (by rw [hr']; exact rows_le_N hR hl (root_mem L (H + a)))
    have hsub_mem : rows 1 (root (rows 1) (H + a) - H) a :=
      (shift_iff_N hR hl hH a _ hsub_le 1 le_rfl hl).1 (by rw [hr']; exact root_mem L (H + a))
    have hsub_le_root : root (rows 1) a ≤ root (rows 1) (H + a) - H :=
      csInf_le (OrderBot.bddBelow _) hsub_mem
    rw [← hr']
    exact (add_le_add_iff_left H).2 hsub_le_root

/-- Row-`k` minimality: no `u < a` satisfies `rows k u a`. -/
def MinKN (rows : Rows) (k : ℕ) (a : O) : Prop := ∀ u < a, ¬ rows k u a

/-- Row-`k` reach endpoint: `H` is the greatest `y` with `rows k κ y`. -/
def IsLhKN (rows : Rows) (k : ℕ) (κ H : O) : Prop := IsGreatest {y | rows k κ y} H

theorem minK_add_iff_of_wall_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H a : O} (hH : Wall (rows 1) H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) (ha0 : 0 < a) :
    MinKN rows k (H + a) ↔ MinKN rows k a := by
  constructor
  · intro h u hu hru
    exact h (H + u) ((add_lt_add_iff_left H).2 hu)
      ((shift_iff_N hR hl hH a u hu.le k hk1 hkl).2 hru)
  · intro h u hu hru
    rcases le_or_gt u H with huH | huH
    · exact wall_not_rows_N hH hR hl hk1 hkl huH (lt_add_pos_N H ha0) hru
    · have hu' : H + (u - H) = u := Ordinal.add_sub_cancel_of_le huH.le
      have hlt : u - H < a := (add_lt_add_iff_left H).1 (by rwa [hu'])
      rw [← hu'] at hru
      exact h (u - H) hlt ((shift_iff_N hR hl hH a (u - H) hlt.le k hk1 hkl).1 hru)

theorem isLhK_add_iff_of_wall_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : Wall (rows 1) H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) (κ b : O) :
    IsLhKN rows k (H + κ) (H + b) ↔ IsLhKN rows k κ b := by
  constructor
  · intro ⟨hmem, hub⟩
    refine ⟨(shift_iff_N hR hl hH b κ ((add_le_add_iff_left H).1 (rows_le_N hR hkl hmem)) k hk1 hkl).1 hmem,
      fun y hy => ?_⟩
    have hle : κ ≤ y := rows_le_N hR hkl hy
    exact (add_le_add_iff_left H).1
      (hub ((shift_iff_N hR hl hH y κ hle k hk1 hkl).2 hy))
  · intro ⟨hmem, hub⟩
    refine ⟨(shift_iff_N hR hl hH b κ (rows_le_N hR hkl hmem) k hk1 hkl).2 hmem,
      fun y hy => ?_⟩
    have hHy : H ≤ y := le_self_add.trans (rows_le_N hR hkl hy)
    have hy' : H + (y - H) = y := Ordinal.add_sub_cancel_of_le hHy
    have hle : κ ≤ y - H := (add_le_add_iff_left H).1 (by rw [hy']; exact rows_le_N hR hkl hy)
    rw [← hy'] at hy ⊢
    exact (add_le_add_iff_left H).2 (hub ((shift_iff_N hR hl hH (y - H) κ hle k hk1 hkl).1 hy))

end ComponentShiftLaws

/-! ### 6. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmegaSqPlus2 : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩

/-- `endpoint ω = ω + 1`, `endpoint (ω^2) = ω^2 + 2`, `endpoint (ω^ω) = ω^ω + ω + 1` (verified by `decide`). -/
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_reaches_succ : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_omegaSq_endpoint : endpoint nOmegaSq.val = nOmegaSqPlus2.val := by decide
theorem r1calc_omegaPowOmega_endpoint :
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide

end CalcChecks

end LogicUnity.CrossRepo.RnGeneralWallShiftKappa

#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.definableN
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.sigma_combine
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.sigma_disj_list
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.feferman_vaught_shift
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.relativize_ge_H
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.lift_blocks_N
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.lower_blocks_N
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.shift_iff_N
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.hardWall_add_N
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.wall_add_iff_of_wall_N
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.min1_add_iff_of_wall_N
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.isLh_add_iff_of_wall_N
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.root_add_of_wall_N
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.minK_add_iff_of_wall_N
#print axioms LogicUnity.CrossRepo.RnGeneralWallShiftKappa.isLhK_add_iff_of_wall_N
