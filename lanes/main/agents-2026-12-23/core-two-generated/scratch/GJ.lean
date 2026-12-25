import LogicUnity.CrossRepo.RoadFreeExtMain

/-!
# Carlson's generating rules as a program on finite data

`Fs` is a stage given by finite data: the rational numbers that name the points, finitely many generators of relation 1, the pairs of relation 2, and the earlier sets of
points. `step` tests by finite search whether a task is an allowed insertion, and inserts. `tk` is a list of all tasks in which each task returns. `stg k n` is the stage
after `n` tasks, from a chain of `k` points. All definitions compile and can be run (`#eval`).
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open RoadFree (Tm il ir ev)

/-- A stage as finite data. -/
structure Fs where
  Z : Finset ℚ
  g1 : Finset (ℚ × List ℚ)
  g2 : Finset (ℚ × ℚ)
  hist : Finset (Finset ℚ)

namespace Fs

/-- Relation 1 of a stage. -/
def R1 (D : Fs) (x : ℚ) (l : List ℚ) : Prop := (∀ e ∈ l, e ∈ D.Z) ∧ l.Pairwise (· ≥ ·) ∧ [x] < l ∧ ∃ p ∈ D.g1, p.1 = x ∧ l ≤ p.2

instance (D : Fs) (x l) : Decidable (D.R1 x l) := by unfold R1; infer_instance

/-- The largest name below `d`. -/
def low (Z : Finset ℚ) (d : ℚ) : ℚ := if h : (Z.filter (· < d)).Nonempty then (Z.filter (· < d)).max' h else d - 1

/-- `n` places directly below `d`. -/
def pos (Z : Finset ℚ) (d : ℚ) (n : ℕ) (i : Fin n) : ℚ := low Z d + (d - low Z d) * (((i : ℕ) + 1 : ℚ) / (n + 1))

/-- The parameters of an entry lie in `F`. -/
def inF {n : ℕ} (F : Finset ℚ) (z : ℚ ⊕ₗ Fin n) : Prop := match ofLex z with
  | .inl x => x ∈ F
  | .inr _ => True

instance {n : ℕ} (F : Finset ℚ) (z : ℚ ⊕ₗ Fin n) : Decidable (inF F z) := by unfold inF; split <;> infer_instance

/-- `P` is the full pattern of the points `g i` with parameters in `F`. -/
def full (D : Fs) (P : Tm ℚ) (g : Fin P.n → ℚ) (F : Finset ℚ) : Prop :=
  P.P1 = (Finset.univ ×ˢ (P.P1.image Prod.snd ∪ Finset.univ.image fun j => [ir j])).filter
    (fun p => (∀ z ∈ p.2, inF F z) ∧ D.R1 (g p.1) (p.2.map (ev id g))) ∧
  P.P2 = Finset.univ.filter (fun p => (g p.1, g p.2) ∈ D.g2) ∧
  P.Px = (F ×ˢ Finset.univ).filter fun p => (p.1, g p.2) ∈ D.g2

instance (D : Fs) (P : Tm ℚ) (g F) : Decidable (D.full P g F) := by unfold full; infer_instance

/-- Downward reflection for relation 1. -/
def dn1 (D : Fs) (d : ℚ) (P : Tm ℚ) (μ : Finset (Fin P.n)) (g : Fin P.n → ℚ) (F : Finset ℚ) : Prop :=
  μ = ∅ ∧ (∀ x ∈ F, x < d) ∧ ∃ p ∈ D.g1, p.1 = d ∧ (∀ i, d ≤ g i ∧ [g i] < p.2) ∧ ∀ q ∈ P.P1, q.2.map (ev id g) < p.2

/-- `F` holds enough sources of relation 2. -/
def srcs (D : Fs) (d : ℚ) {n : ℕ} (g : Fin n → ℚ) (F : Finset ℚ) : Prop :=
  ∀ x ∈ D.Z, ∀ i, (x, d) ∈ D.g2 ∧ (x, g i) ∈ D.g2 → ∃ x' ∈ F, (x' = x ∨ (x, x') ∈ D.g2) ∧ (x', g i) ∈ D.g2

instance (D : Fs) (d) {n : ℕ} (g : Fin n → ℚ) (F) : Decidable (D.srcs d g F) := by unfold srcs; infer_instance

/-- Downward reflection for relation 2. -/
def dn2 (D : Fs) (d : ℚ) (P : Tm ℚ) (μ : Finset (Fin P.n)) (g : Fin P.n → ℚ) (F : Finset ℚ) : Prop :=
  (∀ x ∈ F, x < d) ∧ ∃ b ∈ D.Z, (d, b) ∈ D.g2 ∧ (∀ i, d ≤ g i ∧ g i < b) ∧
    D.srcs d g F ∧ μ = Finset.univ.filter fun i => D.R1 (g i) [b]

/-- Upward reflection. -/
def upw (D : Fs) (d : ℚ) (P : Tm ℚ) (μ : Finset (Fin P.n)) (g : Fin P.n → ℚ) (F : Finset ℚ) : Prop :=
  μ = ∅ ∧ ∃ M ∈ D.hist, ∃ a ∈ M, (a, d) ∈ D.g2 ∧ (∀ i, g i < a ∧ ∀ z ∈ M, z < a → z < g i) ∧ ∀ x ∈ F, x < a ∧ x ∈ M

instance (D : Fs) (d P μ g F) : Decidable (D.dn1 d P μ g F) := by unfold dn1; infer_instance
instance (D : Fs) (d P μ g F) : Decidable (D.dn2 d P μ g F) := by unfold dn2; infer_instance
instance (D : Fs) (d P μ g F) : Decidable (D.upw d P μ g F) := by unfold upw; infer_instance

/-- The insertion is allowed. A finite search. -/
def move (D : Fs) (d : ℚ) (P : Tm ℚ) (μ : Finset (Fin P.n)) : Prop :=
  ∃ g ∈ Fintype.piFinset fun _ : Fin P.n => D.Z, (∀ i j, i < j → g i < g j) ∧ ∃ F ∈ D.Z.powerset, D.full P g F ∧
    (D.dn1 d P μ g F ∨ D.dn2 d P μ g F ∨ D.upw d P μ g F)

instance (D : Fs) (d P μ) : Decidable (D.move d P μ) := by unfold move; infer_instance

/-- The stage after the insertion of `P` directly below `d`. -/
def insert (D : Fs) (d : ℚ) (P : Tm ℚ) (μ : Finset (Fin P.n)) : Fs :=
  let w := pos D.Z d P.n
  let Z := D.Z ∪ Finset.univ.image w
  { Z := Z
    g1 := D.g1 ∪ P.P1.image (fun p => (w p.1, p.2.map (ev id w))) ∪ μ.image (fun i => (w i, [d])) ∪
      ((μ ×ˢ D.g1).filter fun p => p.2.1 = d).image fun p => (w p.1, p.2.2)
    g2 := D.g2 ∪ ((P.Px ×ˢ D.Z).filter fun p => p.1.1 = p.2 ∨ (p.2, p.1.1) ∈ D.g2).image (fun p => (p.2, w p.1.2)) ∪
      P.P2.image fun p => (w p.1, w p.2)
    hist := Insert.insert Z D.hist }

/-- A task: a place, a pattern, and marks. -/
abbrev Task := ℚ × Σ P : Tm ℚ, Finset (Fin P.n)

/-- One step. -/
def step (D : Fs) (t : Task) : Fs := if D.move t.1 t.2.1 t.2.2 then D.insert t.1 t.2.1 t.2.2 else D

end Fs

/-! ### The list of the tasks -/

instance (n : ℕ) : Encodable (ℚ ⊕ₗ Fin n) := inferInstanceAs (Encodable (ℚ ⊕ Fin n))

/-- Patterns as tuples. -/
def tmEquiv : Tm ℚ ≃ Σ n : ℕ, Finset (Fin n × List (ℚ ⊕ₗ Fin n)) × Finset (Fin n × Fin n) × Finset (ℚ × Fin n) where
  toFun P := ⟨P.n, P.P1, P.P2, P.Px⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Encodable (Tm ℚ) := Encodable.ofEquiv _ tmEquiv

/-- The list of tasks; each task occurs infinitely often. -/
def tk (n : ℕ) : Fs.Task := (Encodable.decode (α := Fs.Task) n.unpair.1).getD (0, ⟨⟨0, ∅, ∅, ∅⟩, ∅⟩)

lemma tk_often (t : Fs.Task) (m : ℕ) : ∃ n ≥ m, tk n = t :=
  ⟨Nat.pair (Encodable.encode t) m, Nat.right_le_pair _ m, by simp [tk]⟩

/-! ### The stages -/

/-- The start: a chain of `k` points, named `0, …, k - 1`. -/
def chn (k : ℕ) : Fs :=
  let Z := Finset.univ.image fun i : Fin k => ((i : ℕ) : ℚ)
  let c := Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2
  ⟨Z, c.image fun p => (((p.1 : ℕ) : ℚ), [((p.2 : ℕ) : ℚ)]), c.image fun p => (((p.1 : ℕ) : ℚ), ((p.2 : ℕ) : ℚ)), {Z}⟩

/-- **The stages**, as a program. -/
def stg (k : ℕ) : ℕ → Fs
  | 0 => chn k
  | n + 1 => (stg k n).step (tk n)

/-- The names of the points after `n` tasks. -/
def names (k n : ℕ) : List ℚ := (stg k n).Z.sort (· ≤ ·)

#eval names 3 20
#eval (let D := (chn 2).step (1, ⟨⟨1, ∅, ∅, ∅⟩, ∅⟩); D.Z.sort (· ≤ ·))
#eval (let D := (chn 2).step (0, ⟨⟨1, ∅, ∅, ∅⟩, ∅⟩); D.Z.sort (· ≤ ·))
#print axioms stg

end LogicUnity.CrossRepo.RoadCoreGen
