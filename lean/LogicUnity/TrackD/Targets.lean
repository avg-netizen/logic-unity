import Proofs.III25.DyadicLD
import LogicUnity.TrackA.Foundations

/-!
# LogicUnity.TrackD.Targets

Starter Lean 4 definitions, verified baseline constraints, and universal `Prop`
targets for Track D (Equational Reflection & Algebraic Introspection). Zero `sorry`.
-/

namespace LogicUnity.TrackD

/-! ### 1. Seeded finite tables and neighboring equational laws -/

/-- A binary operation on `Fin N` (`0`-indexed, representing residues mod `N`
with generator `1` acting as successor `a * 1 = a + 1 mod N`). -/
structure SeededTable (N : ℕ) (hpos : 0 < N) where
  op : Fin N → Fin N → Fin N
  seed : ∀ a : Fin N, op a ⟨1 % N, Nat.mod_lt _ hpos⟩ =
    ⟨(a.val + 1) % N, Nat.mod_lt _ hpos⟩

def IsAssociative {α : Type*} (op : α → α → α) : Prop :=
  ∀ a b c, op a (op b c) = op (op a b) c

def IsLeftDistributive {α : Type*} (op : α → α → α) : Prop :=
  ∀ a b c, op a (op b c) = op (op a b) (op a c)

def IsRightDistributive {α : Type*} (op : α → α → α) : Prop :=
  ∀ a b c, op (op a b) c = op (op a c) (op b c)

def IsIdempotent {α : Type*} (op : α → α → α) : Prop :=
  ∀ a, op a a = a

def IsMedial {α : Type*} (op : α → α → α) : Prop :=
  ∀ a b c d, op (op a b) (op c d) = op (op a c) (op b d)

/-! ### 2. Verified baseline constraints (flat vs. Laver behavior) -/

/-- **Constraint D-C2:** No idempotent operation on `Fin N` (`N ≥ 2`) satisfies
the successor seed `a * 1 = a + 1 mod N`. -/
theorem no_idempotent_cyclic_table {N : ℕ} (hpos : 0 < N) (hN : 2 ≤ N)
    (T : SeededTable N hpos) : ¬ IsIdempotent T.op := by
  intro hidem
  let one : Fin N := ⟨1 % N, Nat.mod_lt _ hpos⟩
  have h1 := hidem one
  have h2 := T.seed one
  rw [h1] at h2
  have hval := congrArg Fin.val h2
  dsimp [one] at hval
  have h1mod : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hval
  by_cases hN2 : N = 2
  · subst hN2; simp at hval
  · have h2mod : (1 + 1) % N = 2 := Nat.mod_eq_of_lt (by omega)
    rw [h2mod] at hval
    omega

/-- **Constraint D-C1:** An associative seeded table on `Fin N` (`N ≥ 2`) with
`a * 0 = a` (identity `0`, matching `a * N = a` in 1-indexed Laver tables) is
uniquely addition mod `N`: completely flat, with no Laver-style period hierarchy. -/
theorem associative_cyclic_table_is_add {N : ℕ} (hpos : 0 < N) (hN : 2 ≤ N)
    (T : SeededTable N hpos)
    (hassoc : IsAssociative T.op)
    (hzero : ∀ a : Fin N, T.op a ⟨0, hpos⟩ = a) :
    ∀ a b : Fin N, (T.op a b).val = (a.val + b.val) % N := by
  intro a b
  let one : Fin N := ⟨1 % N, Nat.mod_lt _ hpos⟩
  have h1mod : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  have hstep : ∀ (x : Fin N) (k : ℕ) (hk : k < N),
      (T.op x ⟨k, hk⟩).val = (x.val + k) % N := by
    intro x k
    induction k with
    | zero =>
      intro hk
      rw [hzero x]
      simp [Nat.mod_eq_of_lt x.isLt]
    | succ k ih =>
      intro hk
      have hk' : k < N := Nat.lt_of_succ_lt hk
      have hseed1 : T.op ⟨k, hk'⟩ one = ⟨k + 1, hk⟩ := by
        ext
        have hs := congrArg Fin.val (T.seed ⟨k, hk'⟩)
        simpa [one, h1mod, Nat.mod_eq_of_lt hk] using hs
      have hmul : T.op x ⟨k + 1, hk⟩ = T.op (T.op x ⟨k, hk'⟩) one := by
        rw [← hseed1, hassoc]
      rw [hmul]
      have hs := congrArg Fin.val (T.seed (T.op x ⟨k, hk'⟩))
      rw [ih hk'] at hs
      rw [hs]
      dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  exact hstep a b.val b.isLt

/-! ### 3. Open universal targets for Track D (zero `sorry`) -/

/-- **Target `LU-D-Q1a` (Two-sided self-distributivity):** Test whether any seeded
table of size `N ≥ 4` with `a * 0 = a` can be *both* left and right
self-distributive (expected: collapse / impossibility for `N ≥ 4`).

STATUS (D-R01): proved — `ProofsSeeded.target_twoSidedLD_impossible` — but the statement
does not test two-sidedness: left distributivity with `a * 0 = a` already forces
idempotence (`ld_rightId_impossible`, `N ≥ 2`). The Laver tables have `a * 0 = 0`, not
`a * 0 = a`. The statement without the identity hypothesis is `ProofsSeeded.no_two_sided`
(`N ≥ 2`): right distributivity alone leaves the single table `a * b = a + 1`. -/
def Target_TwoSidedLD_Impossible : Prop :=
  ∀ (N : ℕ) (hpos : 0 < N), 4 ≤ N →
    ∀ T : SeededTable N hpos,
      (∀ a : Fin N, T.op a ⟨0, hpos⟩ = a) →
      ¬ (IsLeftDistributive T.op ∧ IsRightDistributive T.op)

/-- **Target `LU-D-Q1b` (Medial / entropic seeded tables):** Test whether every
medial seeded table with right identity `0` collapses to a flat abelian/affine
operation (no super-linear period growth).

STATUS (D-R01): proved — `ProofsSeeded.target_medial_flat`. Without the identity a medial
seeded table is determined by its column `0` (`medial_determined`) and need not be
addition. -/
def Target_Medial_Flat : Prop :=
  ∀ (N : ℕ) (hpos : 0 < N), 2 ≤ N →
    ∀ T : SeededTable N hpos,
      (∀ a : Fin N, T.op a ⟨0, hpos⟩ = a) →
      IsMedial T.op →
      ∀ a b : Fin N, (T.op a b).val = (a.val + b.val) % N

/-- **Target `LU-D-Q2` (Algebraic introspection frame):** A minimal abstract
interface for a shelf-indexed stratified knowledge system (where algebraic
self-application `a ↦ op a b` witnesses epistemic collapse `K a φ ↔ K b φ`).

STATUS (D-R02): as stated the interface constrains nothing
(`ProofsFrames.frame_unconstrained`), and tying `rel` to `op` without a condition on the
sentence is degenerate on seeded tables (`collapse_right_degenerate`,
`collapse_left_degenerate`). Replacement: `ProofsFrames.ElementaryFrame`. -/
structure AlgebraicEpistemicFrame (Idx Sent : Type) where
  op : Idx → Idx → Idx
  ld : IsLeftDistributive op
  rel : Idx → Idx → Prop
  knows : Idx → Sent → Prop
  collapse : ∀ a b φ, rel a b → (knows a φ ↔ knows b φ)

#print axioms no_idempotent_cyclic_table
#print axioms associative_cyclic_table_is_add

end LogicUnity.TrackD
