import OriginalProblems.Patterns
import Proofs.N27.Presents
import R1Calculator.Semantics

/-!
# The pure-R1 calculator and the multi-row presentation use the same semantics

This is a syntax bridge between the two existing full Boolean Sigma-one
languages. The calculator puts parameters before witnesses and uses finite
indices; OriginalProblems puts witnesses first and uses scoped natural indices.

No ordinal calibration or finite-pattern supplier is assumed. Every pure
order-one presenting system has its first row equal to PureR1.R1 globally.
-/

namespace LogicUnity.CrossRepo.RnSemanticPresentation

open OriginalProblems.Patterns

/-- The one-block elementarity condition appearing at row 1. -/
def OneElementary (rows : Rows) (a b : Ord) : Prop :=
  ∀ (blocks : List ℕ), blocks.length ≤ 1 →
    ∀ (n : ℕ) (p : Matrix), p.inScope (blocks.sum + n) → ∀ v : ℕ → Ord,
      (∀ i < n, v i < a) →
      (sigma rows (· ≤ 1) false a p blocks v ↔
        sigma rows (· ≤ 1) false b p blocks v)

/-- Translate a scoped natural-index matrix, with any desired variable reindexing. -/
def toTyped {n l : ℕ} (p : Matrix) (hs : p.inScope n)
    (slot : Fin n → Fin l) : R1Calculator.PureR1.Matrix l :=
  match p with
  | .eqn i j => .equal (slot ⟨i, hs.1⟩) (slot ⟨j, hs.2⟩)
  | .le i j => .lessEqual (slot ⟨i, hs.1⟩) (slot ⟨j, hs.2⟩)
  | .row k i j =>
      match k with
      | 0 => .lessEqual (slot ⟨i, hs.1⟩) (slot ⟨j, hs.2⟩)
      | 1 => .first (slot ⟨i, hs.1⟩) (slot ⟨j, hs.2⟩)
      | _ + 2 => .falsum
  | .add _ _ _ => .falsum
  | .neg q => .neg (toTyped q hs slot)
  | .conj p q => .conj (toTyped p hs.1 slot) (toTyped q hs.2 slot)

theorem toTyped_eval (rows : Rows)
    (h0 : ∀ a b, rows 0 a b ↔ a ≤ b)
    {n l : ℕ} (p : Matrix) (hs : p.inScope n) (slot : Fin n → Fin l)
    (v : Fin l → Ord) (u : ℕ → Ord)
    (hu : ∀ i : Fin n, v (slot i) = u i.val) :
    (toTyped p hs slot).realize (rows 1) v ↔ p.eval rows (· ≤ 1) false u := by
  induction p with
  | eqn i j => simp [toTyped, R1Calculator.PureR1.Matrix.realize, Matrix.eval, hu]
  | le i j => simp [toTyped, R1Calculator.PureR1.Matrix.realize, Matrix.eval, hu]
  | row k i j =>
      rcases k with _ | _ | k
      · simp [toTyped, R1Calculator.PureR1.Matrix.realize, Matrix.eval, hu, h0]
      · simp [toTyped, R1Calculator.PureR1.Matrix.realize, Matrix.eval, hu]
      · simp [toTyped, R1Calculator.PureR1.Matrix.realize, Matrix.eval]
  | add i j k => simp [toTyped, R1Calculator.PureR1.Matrix.realize, Matrix.eval]
  | neg p ih =>
      exact not_congr (ih hs)
  | conj p q ihp ihq =>
      exact and_congr (ihp hs.1) (ihq hs.2)

/-- Translate a typed matrix back to natural indices. The false formula uses
a dummy equality, so scoping this translation requires a nonempty slot set. -/
def toRaw {n : ℕ} (slot : Fin n → ℕ) : R1Calculator.PureR1.Matrix n → Matrix
  | .falsum => .neg (.eqn 0 0)
  | .equal i j => .eqn (slot i) (slot j)
  | .lessEqual i j => .le (slot i) (slot j)
  | .first i j => .row 1 (slot i) (slot j)
  | .neg p => .neg (toRaw slot p)
  | .conj p q => .conj (toRaw slot p) (toRaw slot q)
  | .disj p q => .neg (.conj (.neg (toRaw slot p)) (.neg (toRaw slot q)))

theorem toRaw_scope {n N : ℕ} (slot : Fin n → ℕ) (hN : 0 < N)
    (hslot : ∀ i, slot i < N) (p : R1Calculator.PureR1.Matrix n) :
    (toRaw slot p).inScope N := by
  induction p with
  | falsum => exact ⟨hN, hN⟩
  | equal i j => exact ⟨hslot i, hslot j⟩
  | lessEqual i j => exact ⟨hslot i, hslot j⟩
  | first i j => exact ⟨hslot i, hslot j⟩
  | neg p ih => exact ih
  | conj p q ihp ihq => exact ⟨ihp, ihq⟩
  | disj p q ihp ihq => exact ⟨ihp, ihq⟩

theorem toRaw_eval (rows : Rows) {n : ℕ} (slot : Fin n → ℕ)
    (p : R1Calculator.PureR1.Matrix n) (v : ℕ → Ord) :
    (toRaw slot p).eval rows (· ≤ 1) false v ↔
      p.realize (rows 1) (fun i => v (slot i)) := by
  classical
  induction p with
  | falsum => simp [toRaw, Matrix.eval, R1Calculator.PureR1.Matrix.realize]
  | equal i j => rfl
  | lessEqual i j => rfl
  | first i j => simp [toRaw, Matrix.eval, R1Calculator.PureR1.Matrix.realize]
  | neg p ih => exact not_congr ih
  | conj p q ihp ihq => exact and_congr ihp ihq
  | disj p q ihp ihq =>
      simpa only [toRaw, Matrix.eval, R1Calculator.PureR1.Matrix.realize, not_and_or, not_not]
        using or_congr ihp ihq

/-- Extend the finite parameter tuple outside its scope by zero. -/
def params {n : ℕ} (v : Fin n → Ord) (i : ℕ) : Ord :=
  if hi : i < n then v ⟨i, hi⟩ else 0

/-- The witness-first assignment used by OriginalProblems.sigma. -/
def prepend {m : ℕ} (w : Fin m → Ord) (v : ℕ → Ord) (i : ℕ) : Ord :=
  if hi : i < m then w ⟨i, hi⟩ else v (i - m)

/-- A parameter-first slot read in a witness-first assignment. -/
def rawSlot (n m : ℕ) (i : Fin (n + m)) : ℕ :=
  if i.val < n then m + i.val else i.val - n

theorem rawSlot_lt (n m : ℕ) (i : Fin (n + m)) : rawSlot n m i < m + n := by
  have := i.isLt
  simp only [rawSlot]
  split <;> omega

theorem prepend_rawSlot {n m : ℕ} (v : Fin n → Ord) (w : Fin m → Ord)
    (i : Fin (n + m)) :
    prepend w (params v) (rawSlot n m i) = Fin.append v w i := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hn : m + j.val - m < n := by omega
    simp [rawSlot, prepend, params, j.isLt, show ¬ m + j.val < m by omega]
  · intro j
    have hnm : ¬ n + j.val < n := by omega
    simp [rawSlot, prepend, hnm, j.isLt]

theorem sigma_toRaw (rows : Rows) (bound : Ord) (n m : ℕ)
    (p : R1Calculator.PureR1.Matrix (n + m)) (v : Fin n → Ord) :
    sigma rows (· ≤ 1) false bound (.neg (toRaw (rawSlot n m) p)) [m] (params v) ↔
      R1Calculator.PureR1.sigma1Truth (rows 1) bound n m p v := by
  simp only [sigma, Matrix.eval, not_not, R1Calculator.PureR1.sigma1Truth, R1Calculator.PureR1.TupleBelow]
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  change (toRaw (rawSlot n m) p).eval rows (· ≤ 1) false (prepend w (params v)) ↔ _
  rw [toRaw_eval]
  have hv : (fun i => prepend w (params v) (rawSlot n m i)) = Fin.append v w :=
    funext (prepend_rawSlot v w)
  rw [hv]

/-- A witness-first slot read in the calculator's parameter-first assignment. -/
def typedSlot (m n : ℕ) (i : Fin (m + n)) : Fin (n + m) :=
  if hi : i.val < m then ⟨n + i.val, by omega⟩ else ⟨i.val - m, by omega⟩

theorem append_typedSlot {m n : ℕ} (v : ℕ → Ord) (w : Fin m → Ord)
    (i : Fin (m + n)) :
    Fin.append (fun j : Fin n => v j.val) w (typedSlot m n i) = prepend w v i.val := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [typedSlot, Fin.val_castAdd, j.isLt, dite_true, prepend]
    change Fin.append (fun j : Fin n => v j.val) w (Fin.natAdd n j) = _
    simp
  · intro j
    have hmn : ¬ m + j.val < m := by omega
    simp only [typedSlot, Fin.val_natAdd, hmn, dite_false, Nat.add_sub_cancel_left, prepend]
    change Fin.append (fun j : Fin n => v j.val) w (Fin.castAdd m j) = _
    simp

theorem sigma_toTyped (rows : Rows) (h0 : ∀ a b, rows 0 a b ↔ a ≤ b)
    (bound : Ord) (n m : ℕ) (p : Matrix) (hs : p.inScope (m + n)) (v : ℕ → Ord) :
    sigma rows (· ≤ 1) false bound p [m] v ↔
      R1Calculator.PureR1.sigma1Truth (rows 1) bound n m (.neg (toTyped p hs (typedSlot m n)))
        (fun i : Fin n => v i.val) := by
  simp only [sigma, R1Calculator.PureR1.sigma1Truth, R1Calculator.PureR1.TupleBelow, R1Calculator.PureR1.Matrix.realize]
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  change ¬ p.eval rows (· ≤ 1) false (prepend w v) ↔ _
  exact not_congr (toTyped_eval rows h0 p hs (typedSlot m n)
    (Fin.append (fun i : Fin n => v i.val) w) (prepend w v)
    (append_typedSlot v w)).symm

/-- Exact equivalence of the two Sigma-one elementarity conditions.
The zero-witness case is handled directly, preserving empty structures. -/
theorem oneElementary_iff (rows : Rows) (h0 : ∀ a b, rows 0 a b ↔ a ≤ b)
    (a b : Ord) :
    OneElementary rows a b ↔ R1Calculator.PureR1.Sigma1Elementary (rows 1) a b := by
  constructor
  · intro h n m p v hv
    by_cases hm : m = 0
    · subst m
      constructor <;> rintro ⟨w, _, hp⟩ <;>
        exact ⟨w, (fun i => Fin.elim0 i), hp⟩
    · have hs : (Matrix.neg (toRaw (rawSlot n m) p)).inScope ([m].sum + n) := by
        apply toRaw_scope
        · simp only [List.sum_singleton]; omega
        · intro i
          simpa only [List.sum_singleton] using rawSlot_lt n m i
      have hpar : ∀ i < n, params v i < a := by
        intro i hi
        simpa [params, hi] using hv ⟨i, hi⟩
      have hh := h [m] (by simp) n (.neg (toRaw (rawSlot n m) p)) hs (params v) hpar
      simpa only [sigma_toRaw] using hh
  · intro h blocks hb n p hs v hv
    cases blocks with
    | nil => exact Iff.rfl
    | cons m rest =>
        have hr : rest = [] := by
          cases rest with
          | nil => rfl
          | cons k tail => simp at hb
        subst rest
        have hscope : p.inScope (m + n) := by simpa using hs
        have hpar : R1Calculator.PureR1.TupleBelow a (fun i : Fin n => v i.val) :=
          fun i => hv i.val i.isLt
        exact (sigma_toTyped rows h0 a n m p hscope v).trans
          ((h n m (.neg (toTyped p hscope (typedSlot m n)))
            (fun i : Fin n => v i.val) hpar).trans
              (sigma_toTyped rows h0 b n m p hscope v).symm)

/-- Every pure order-one presenting relation is the standalone calculator R1.
The proof uses the calculator's already proved recursive uniqueness theorem. -/
theorem first_eq_pureR1 {rows : Rows} (hR : presents (· ≤ 1) false rows) :
    rows 1 = R1Calculator.PureR1.R1 := by
  apply R1Calculator.PureR1.R1_unique
  intro a b
  have h : rows 1 a b ↔ a ≤ b ∧ OneElementary rows a b :=
    hR.2 1 (by decide) (by decide) a b
  exact h.trans (and_congr Iff.rfl (oneElementary_iff rows hR.1 a b))

theorem first_iff_pureR1 {rows : Rows} (hR : presents (· ≤ 1) false rows) (a b : Ord) :
    rows 1 a b ↔ R1Calculator.PureR1.R1 a b := by
  rw [first_eq_pureR1 hR]

/-- The canonical N27 presentation and the pure-R1 calculator agree globally. -/
theorem canonical_first_iff (a b : Ord) :
    Proofs.N27.canon (· ≤ 1) false 1 a b ↔ R1Calculator.PureR1.R1 a b :=
  first_iff_pureR1 (Proofs.N27.presents_canon (· ≤ 1) false) a b

end LogicUnity.CrossRepo.RnSemanticPresentation

#print axioms LogicUnity.CrossRepo.RnSemanticPresentation.oneElementary_iff
#print axioms LogicUnity.CrossRepo.RnSemanticPresentation.first_eq_pureR1
#print axioms LogicUnity.CrossRepo.RnSemanticPresentation.first_iff_pureR1
#print axioms LogicUnity.CrossRepo.RnSemanticPresentation.canonical_first_iff
