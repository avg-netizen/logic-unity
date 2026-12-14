import OriginalProblems.Patterns

/-!
# Finite-diagram caps for every presenting R_n

A positive resemblance row reflects every finite signed quantifier-free diagram
in the available language, with parameters fixed below its source.  The pair cap
is one instance; arbitrary finite chains give a hierarchy of threshold caps.

No value for any threshold, and no correspondence with Qi ranks, is assumed or
deduced here.  In particular a witness at the target endpoint is not below it.
-/

namespace LogicUnity.CrossRepo.RnFiniteDiagramCap

open OriginalProblems.Patterns

/-- Prepend a finite tuple to the fixed parameter assignment. -/
def assign {m : ℕ} (w : Fin m → Ord) (v : ℕ → Ord) (i : ℕ) : Ord :=
  if h : i < m then w ⟨i, h⟩ else v (i - m)

/-- A finite tuple realizing a quantifier-free matrix inside a prefix. -/
def RealizedBelow (rows : Rows) (allowed : ℕ → Prop) (additive : Bool)
    (m : ℕ) (p : Matrix) (v : ℕ → Ord) (bound : Ord) : Prop :=
  ∃ w : Fin m → Ord, (∀ i, w i < bound) ∧ p.eval rows allowed additive (assign w v)

theorem sigma_exists_iff (rows : Rows) (allowed : ℕ → Prop) (additive : Bool)
    (m : ℕ) (p : Matrix) (v : ℕ → Ord) (bound : Ord) :
    sigma rows allowed additive bound (.neg p) [m] v ↔
      RealizedBelow rows allowed additive m p v bound := by
  classical
  simp only [sigma, Matrix.eval, not_not, RealizedBelow]
  rfl

/-- Signed finite diagrams reflect at every positive allowed row.  Relation labels
in the matrix may be any labels in the language, not only labels below k. -/
theorem finite_diagram_iff {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) {k : ℕ} (hk : 0 < k) (hallowed : allowed k)
    {a b : Ord} (hab : rows k a b) (m n : ℕ) (p : Matrix)
    (hs : p.inScope (m + n)) (v : ℕ → Ord) (hv : ∀ i < n, v i < a) :
    RealizedBelow rows allowed additive m p v a ↔
      RealizedBelow rows allowed additive m p v b := by
  have h := ((hR.2 k hk hallowed a b).1 hab).2 [m] (by simp only [List.length_singleton]; omega)
    n (.neg p) (by simpa [Matrix.inScope] using hs) v hv
  simpa only [sigma_exists_iff] using h

/-- A lower bound for one coordinate of every realization of a finite diagram. -/
def TargetsAbove (rows : Rows) (allowed : ℕ → Prop) (additive : Bool)
    {m : ℕ} (p : Matrix) (v : ℕ → Ord) (d : Fin m) (T : Ord) : Prop :=
  ∀ w : Fin m → Ord, p.eval rows allowed additive (assign w v) → T ≤ w d

/-- Every threshold witnessed strictly below the larger prefix lies strictly
below the source of the reflection row.  This includes signed and arithmetic
diagrams, provided they use the presenting language. -/
theorem threshold_cap {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) {k : ℕ} (hk : 0 < k) (hallowed : allowed k)
    {a b : Ord} (hab : rows k a b) (m n : ℕ) (p : Matrix)
    (hs : p.inScope (m + n)) (v : ℕ → Ord) (hv : ∀ i < n, v i < a)
    (d : Fin m) (T : Ord) (hT : TargetsAbove rows allowed additive p v d T)
    (hb : RealizedBelow rows allowed additive m p v b) : T < a := by
  obtain ⟨w, hw, hp⟩ := (finite_diagram_iff hR hk hallowed hab m n p hs v hv).2 hb
  exact (hT w hp).trans_lt (hw d)

theorem Matrix.scope_mono {p : Matrix} {m n : ℕ} (hmn : m ≤ n)
    (hp : p.inScope m) : p.inScope n := by
  induction p with
  | eqn i j => exact ⟨lt_of_lt_of_le hp.1 hmn, lt_of_lt_of_le hp.2 hmn⟩
  | le i j => exact ⟨lt_of_lt_of_le hp.1 hmn, lt_of_lt_of_le hp.2 hmn⟩
  | row k i j => exact ⟨lt_of_lt_of_le hp.1 hmn, lt_of_lt_of_le hp.2 hmn⟩
  | add i j l =>
      exact ⟨lt_of_lt_of_le hp.1 hmn, lt_of_lt_of_le hp.2.1 hmn,
        lt_of_lt_of_le hp.2.2 hmn⟩
  | neg p ih => exact ih hp
  | conj p q ihp ihq => exact ⟨ihp hp.1, ihq hp.2⟩

/-- Adjacent strict k-edges on n+1 ordered variable slots. -/
def chainMatrix (k : ℕ) : ℕ → Matrix
  | 0 => .eqn 0 0
  | n + 1 => .conj (chainMatrix k n)
      (.conj (.neg (.le (n + 1) n)) (.row k n (n + 1)))

theorem chainMatrix_scope (k n : ℕ) : (chainMatrix k n).inScope (n + 1) := by
  induction n with
  | zero => simp [chainMatrix, Matrix.inScope]
  | succ n ih =>
      refine ⟨Matrix.scope_mono (by omega) ih, ?_⟩
      simp [Matrix.inScope]

theorem chainMatrix_eval (rows : Rows) (allowed : ℕ → Prop) (additive : Bool)
    (k : ℕ) (hk : allowed k) (n : ℕ) (v : ℕ → Ord) :
    (chainMatrix k n).eval rows allowed additive v ↔
      ∀ i < n, v i < v (i + 1) ∧ rows k (v i) (v (i + 1)) := by
  induction n with
  | zero => simp [chainMatrix, Matrix.eval]
  | succ n ih =>
      simp only [chainMatrix, Matrix.eval, not_le, hk, true_and, ih]
      constructor
      · rintro ⟨h, hn⟩ i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact h i hlt
        · exact hn
      · intro h
        exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-- A chain with n strict edges lies entirely inside the prefix. -/
def ChainBelow (rows : Rows) (k n : ℕ) (bound : Ord) : Prop :=
  ∃ w : Fin (n + 1) → Ord, (∀ i, w i < bound) ∧
    ∀ i : Fin n,
      w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩ ∧
      rows k (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)

theorem chain_realized_iff (rows : Rows) (allowed : ℕ → Prop) (additive : Bool)
    (k : ℕ) (hk : allowed k) (n : ℕ) (bound : Ord) :
    RealizedBelow rows allowed additive (n + 1) (chainMatrix k n) (fun _ => 0) bound ↔
      ChainBelow rows k n bound := by
  simp only [RealizedBelow, ChainBelow, chainMatrix_eval rows allowed additive k hk]
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  constructor
  · intro h i
    simpa [assign] using h i.val i.isLt
  · intro h i hi
    simpa [assign, show i < n + 1 by omega, show i + 1 < n + 1 by omega]
      using h ⟨i, hi⟩

/-- Uniform finite-chain cap: any positive reflection row preserves existence of
a chain of every finite length, at every available relation label. -/
theorem chain_cap_iff {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) {r k : ℕ} (hr : 0 < r)
    (har : allowed r) (hak : allowed k) {a b : Ord} (hab : rows r a b) (n : ℕ) :
    ChainBelow rows k n a ↔ ChainBelow rows k n b := by
  have h := finite_diagram_iff hR hr har hab (n + 1) 0 (chainMatrix k n)
    (by simpa using chainMatrix_scope k n) (fun _ => 0)
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  simpa only [chain_realized_iff rows allowed additive k hak] using h

/-- A bound on the last point of every strict k-chain of a fixed length. -/
def ChainTargetsAbove (rows : Rows) (k n : ℕ) (T : Ord) : Prop :=
  ∀ w : Fin (n + 1) → Ord,
    (∀ i : Fin n,
      w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩ ∧
      rows k (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)) →
    T ≤ w (Fin.last n)

theorem chain_threshold_cap {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) {r k : ℕ} (hr : 0 < r)
    (har : allowed r) (hak : allowed k) {a b T : Ord} (hab : rows r a b)
    (n : ℕ) (hT : ChainTargetsAbove rows k n T) (hb : ChainBelow rows k n b) :
    T < a := by
  obtain ⟨w, hw, hchain⟩ := (chain_cap_iff hR hr har hak hab n).2 hb
  exact (hT w hchain).trans_lt (hw (Fin.last n))

/-- A root at or below a chain threshold cannot reach past a whole such chain. -/
theorem no_reach_across_chain {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) {r k : ℕ} (hr : 0 < r)
    (har : allowed r) (hak : allowed k) {a b T : Ord} (ha : a ≤ T)
    (n : ℕ) (hT : ChainTargetsAbove rows k n T) (hb : ChainBelow rows k n b) :
    ¬ rows r a b := fun hab => (chain_threshold_cap hR hr har hak hab n hT hb).not_ge ha

end LogicUnity.CrossRepo.RnFiniteDiagramCap

#print axioms LogicUnity.CrossRepo.RnFiniteDiagramCap.finite_diagram_iff
#print axioms LogicUnity.CrossRepo.RnFiniteDiagramCap.threshold_cap
#print axioms LogicUnity.CrossRepo.RnFiniteDiagramCap.chain_cap_iff
#print axioms LogicUnity.CrossRepo.RnFiniteDiagramCap.chain_threshold_cap
#print axioms LogicUnity.CrossRepo.RnFiniteDiagramCap.no_reach_across_chain
