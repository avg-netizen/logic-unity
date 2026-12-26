-- Origin: logic-lineages, module OriginalProblems.Patterns; 67 of 134 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.RE
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Rank

/-! # Patterns

16 of the 25 declarations of the library file are kept. Used by other files, or end theorems, in the namespace OriginalProblems.Patterns:
`Ord`, `Rows`, `Matrix`, `Matrix.eval`, `sigma`, `Matrix.inScope`, `presents`, `size`, `rel`, `pattern`,
`covers`, `valueIs`, `ii3`, `coreDescription`, `level`, `iv6`.
-/

namespace OriginalProblems.Patterns

abbrev Ord := Ordinal.{0}

abbrev Rows := ℕ → Ord → Ord → Prop

/-- Finite relational language of a prefix: order, the permitted resemblance rows,
and optionally the graph of addition. A missing atom is interpreted as false. -/
inductive Matrix where
  | eqn (i j : ℕ) | le (i j : ℕ) | row (k i j : ℕ) | add (i j l : ℕ)
  | neg (p : Matrix) | conj (p q : Matrix)

def Matrix.eval (rows : Rows) (allowed : ℕ → Prop) (additive : Bool) (v : ℕ → Ord) : Matrix → Prop
  | .eqn i j => v i = v j
  | .le i j => v i ≤ v j
  | .row k i j => allowed k ∧ rows k (v i) (v j)
  | .add i j l => additive = true ∧ v i + v j = v l
  | .neg p => ¬ p.eval rows allowed additive v
  | .conj p q => p.eval rows allowed additive v ∧ q.eval rows allowed additive v

/-- Prenex blocks. Variables are de Bruijn indices, with each new block prepended. -/
def sigma (rows : Rows) (allowed : ℕ → Prop) (additive : Bool) (bound : Ord)
    (p : Matrix) : List ℕ → (ℕ → Ord) → Prop
  | [], v => p.eval rows allowed additive v
  | k :: ks, v => ∃ a : Fin k → Ord, (∀ i, a i < bound) ∧
      ¬ sigma rows allowed additive bound p ks (fun i => if h : i < k then a ⟨i,h⟩ else v (i-k))

/-- Only the first n parameter slots are free. A default outside them must be
irrelevant, especially when the smaller prefix is empty. -/
def Matrix.inScope (n : ℕ) : Matrix → Prop
  | .eqn i j | .le i j | .row _ i j => i < n ∧ j < n
  | .add i j k => i < n ∧ j < n ∧ k < n
  | .neg p => p.inScope n
  | .conj p q => p.inScope n ∧ q.inScope n

def presents (allowed : ℕ → Prop) (additive : Bool) (rows : Rows) : Prop :=
  (∀ a b, rows 0 a b ↔ a ≤ b) ∧ ∀ k, 0 < k → allowed k → ∀ a b,
    rows k a b ↔ a ≤ b ∧ ∀ (blocks : List ℕ), blocks.length ≤ k →
      ∀ (n : ℕ) (p : Matrix), p.inScope (blocks.sum + n) → ∀ v : ℕ → Ord,
      (∀ i < n, v i < a) →
      (sigma rows allowed additive a p blocks v ↔ sigma rows allowed additive b p blocks v)

/-- A finite diagram encoded on an initial segment, with the ordinary order built in.
The code uses a size and a bit matrix for all positive rows. -/
def size (c : ℕ) := c.unpair.1

def rel (c k i j : ℕ) : Prop :=
  if k = 0 then i ≤ j else c.unpair.2.testBit (Nat.pair k (Nat.pair i j)) = true

def pattern (n c : ℕ) : Prop :=
  0 < size c ∧ ∀ k < n, ∀ x < size c, ∀ y < size c, ∀ z < size c,
    rel c (k+1) x x ∧ (rel c (k+1) x y → rel c k x y) ∧
    (rel c (k+1) x y → rel c (k+1) y z → rel c (k+1) x z) ∧
    (rel c k x y → rel c k y z → rel c (k+1) x z → rel c (k+1) x y)

def covers (rows : Rows) (n c : ℕ) (f : Fin (size c) → Ord) :=
  StrictMono f ∧ ∀ k ≤ n, ∀ i j : Fin (size c), rel c k i j → rows k (f i) (f j)

/-- e(P), the largest point of the reverse-lexicographically least cover, is
equivalently the least attainable maximum. No point or root is marked. -/
def valueIs (rows : Rows) (n c : ℕ) (α : Ord) :=
  IsLeast {β | ∃ f : Fin (size c) → Ord, covers rows n c f ∧ IsGreatest (Set.range f) β} α

def ii3 (n : ℕ) (_ : n = 2 ∨ n = 3) (answer : Ord) : Prop :=
  ∃ (rows : Rows) (value : ℕ → Ord), presents (fun _ => True) false rows ∧
    (∀ c, pattern n c → valueIs rows n c (value c)) ∧
    (∃ test : ℕ × ℕ → Bool, Computable test ∧ ∀ a b, pattern n a → pattern n b →
      (test (a,b) = true ↔ value a ≤ value b)) ∧
    Nonempty ((value '' {c | pattern n c}) ≃o Set.Iio answer)

/-- A complete description of a core must identify its ordinal positions, including
possible gaps. The source-specific core extraction and the calibration are explicit inputs. -/
def coreDescription (n : ℕ) (additive : Bool) (core : Rows → Set Ord)
    (positions : Set Ord) (reach : Ord) :=
  ∃ R, presents (· ≤ n) additive R ∧ core R = positions ∧ Nonempty (positions ≃o Set.Iio reach)

/-- IV-6. C₁ consists of the epsilon numbers. Cₙ₊₁ reaches the very next Cₙ
element in the actual additive order-one relation. -/
def level (R : Rows) : ℕ → Set Ord
  | 0 => {a | Ordinal.omega0 ^ a = a}
  | n+1 => {a | a ∈ level R n ∧ ∃ b, IsLeast (level R n ∩ Set.Ioi a) b ∧ R 1 a b}

def iv6 (pi11CAOrdinal : Ord) := ∃ R, presents (· ≤ 1) true R ∧
  IsLeast {a | ∀ n, a ∈ level R n} pi11CAOrdinal

end OriginalProblems.Patterns
