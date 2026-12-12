import Mathlib.Computability.RE
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Exponential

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

/-- II-4, the WQO test for any proposed restriction and combinatorial comparison.
The source also asks for a natural choice and proof-theoretic calibration. -/
def ii4 (n : ℕ) (admit : ℕ → Prop) (embeds : ℕ → ℕ → Prop) :=
  ∀ f : ℕ → ℕ, (∀ i, pattern n (f i) ∧ admit (f i)) →
    ∃ i j, i < j ∧ embeds (f i) (f j)

/-- Compare *all* finite signed diagrams of the actual prefix relations against a
proposed structural description. Finite restrictions or marked trees do not suffice. -/
def exactRows (n : ℕ) (additive : Bool) (description : Rows) :=
  ∃ R : Rows, presents (· ≤ n) additive R ∧ ∀ k ≤ n, ∀ a b, description k a b ↔ R k a b

def ii6Rows := exactRows 2 true
def ii7Rows := exactRows 3 false

/-- A complete description of a core must identify its ordinal positions, including
possible gaps. The source-specific core extraction and the calibration are explicit inputs. -/
def coreDescription (n : ℕ) (additive : Bool) (core : Rows → Set Ord)
    (positions : Set Ord) (reach : Ord) :=
  ∃ R, presents (· ≤ n) additive R ∧ core R = positions ∧ Nonempty (positions ≃o Set.Iio reach)

def ii6Core := coreDescription 2 true
def ii7Core := coreDescription 3 false

/-- IV-6. C₁ consists of the epsilon numbers. Cₙ₊₁ reaches the very next Cₙ
element in the actual additive order-one relation. -/
def level (R : Rows) : ℕ → Set Ord
  | 0 => {a | Ordinal.omega0 ^ a = a}
  | n+1 => {a | a ∈ level R n ∧ ∃ b, IsLeast (level R n ∩ Set.Ioi a) b ∧ R 1 a b}

def iv6 (pi11CAOrdinal : Ord) := ∃ R, presents (· ≤ 1) true R ∧
  IsLeast {a | ∀ n, a ∈ level R n} pi11CAOrdinal

/-- II-5 in the catalogue's mixed-ranked interpretation. Terms here are well-typed
syntax codes. Context and substitution maps range over all legal operations.
The family includes each finite ranked extension with its chosen precedence. -/
structure OrderingInput where
  term : Set ℕ
  sameType : ℕ → ℕ → Prop
  reduction : ℕ → ℕ → Prop  -- source → reduct; beta, D0, DS, R0, RS
  transport : Set (ℕ → Option ℕ)
  ranked : Set ℕ
  rpo : ℕ → ℕ → Prop

def ii5Ordering (presentations : Set OrderingInput) (bh : Ord) := ∀ S ∈ presentations,
  ∃ weak strict : ℕ → ℕ → Prop,
    ComputablePred (fun z : ℕ × ℕ => weak z.1 z.2) ∧
    ComputablePred (fun z : ℕ × ℕ => strict z.1 z.2) ∧
    (∀ a b, weak a b → a ∈ S.term ∧ b ∈ S.term ∧ S.sameType a b) ∧
    (∀ a ∈ S.term, weak a a) ∧ (∀ a b c, weak a b → weak b c → weak a c) ∧ (∀ a b c, strict a b → strict b c → strict a c) ∧
    (∀ a b, strict a b → weak a b) ∧
    (∀ a b c, weak a b → strict b c → strict a c) ∧
    (∀ a b c, strict a b → weak b c → strict a c) ∧
    (∀ f ∈ S.transport, ∀ a b a' b', f a = some a' → f b = some b' →
      (weak a b → weak a' b') ∧ (strict a b → strict a' b')) ∧
    (∀ a b, S.reduction a b → strict a b) ∧
    (∀ a ∈ S.ranked, ∀ b ∈ S.ranked, strict a b ↔ S.rpo a b) ∧
    ∃ h : WellFounded (fun b a => strict a b), (⨆ a : S.term, (h.apply a.val).rank + 1) = bh

def ii5Comparison (source : Set ℕ) (compare : ℕ → ℕ → Prop) :=
  ∃ test : ℕ × ℕ → Bool, Computable test ∧
    ∀ a ∈ source, ∀ b ∈ source, test (a,b) = true ↔ compare a b

end OriginalProblems.Patterns
