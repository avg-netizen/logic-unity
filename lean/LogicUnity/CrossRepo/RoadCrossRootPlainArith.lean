import LogicUnity.CrossRepo.RoadCrossRootPlainMore

/-! # Computing with names, as statements

Statements only, no proofs, as in `RoadCrossRootPlainMain` and `RoadCrossRootPlainMore`: they depend only on mathlib and on definitions of the namespace `Plain`. All of
them are proved in `RoadCrossRootPlainArithProof` (`arithResults`). They belong to section 5 of the exposition, and to sections 2 and 4 for the last two parts and `TapesClosed`.

1. `NamesDecided`, `NamesCompared`, `NamesCanonical`: is a list of moves a name, which of two names is smaller, one name for each ordinal.
2. `ArithKnown`: sum, multiples, x·ω, difference, leading power, kind. `TapesClosed`: sum, product and power by programs on tapes of `OrdW`. `HeightClosed`: below H.
3. `SeqOne`, `SeqKnown`, `Bachmann`, `SeqFormulas`, `SeqRows`: the sequences x[n].
4. `HardyKnown`, `HardyRows`: the Hardy functions along these sequences.
5. `CoveringDecided`, `NarrowKnown`: a program for the covering, and the smaller relation without the clause for ε₀.
6. `RanksOfClass`: the ranks of the recursive class.

A program `Computable f` halts on every input. If an input is not a name, nothing is said about the answer. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith

open PlainMain PlainMore
open scoped Ordinal
open Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. Names -/

/-- A program decides whether a number with a list of moves is a name. -/
def NamesDecided : Prop := ∃ f : Name → Bool, Computable f ∧ ∀ i, f i = true ↔ ∃ x, IsName i x
/-- **A program compares names**: 0, 1, 2 if the first ordinal is smaller, equal, larger. -/
def NamesCompared : Prop := ∃ f : Name × Name → ℕ, Computable f ∧
  ∀ i j x y, IsName i x → IsName j y → (f (i,j) = 0 ∧ x < y ∨ f (i,j) = 1 ∧ x = y ∨ f (i,j) = 2 ∧ y < x)
/-- **Canonical names**: a program takes a name to a name of the same ordinal, and names of the same ordinal to the same name. -/
def NamesCanonical : Prop := ∃ f : Name → Name, Computable f ∧ (∀ i x, IsName i x → IsName (f i) x) ∧
  ∀ i j x, IsName i x → IsName j x → f i = f j

/-! ## 2. Arithmetic -/

/-- A program takes names of x and y to a name of `op x y`. -/
def Computes (op : O → O → O) : Prop := ∃ f : Name × Name → Name, Computable f ∧ ∀ i j x y, IsName i x → IsName j y → IsName (f (i,j)) (op x y)
/-- **Programs on names** for x + y, x·n, x·ω, the difference x − y (the z with y + z = x, and 0 if x < y), the greatest power ω^e that is at most x (for x > 0),
and the kind of x: 0 for zero, 1 for a successor, 2 for a limit. -/
def ArithKnown : Prop :=
  Computes (fun x y => x+y) ∧
  (∃ f : Name × ℕ → Name, Computable f ∧ ∀ i n x, IsName i x → IsName (f (i,n)) (x*(n:O))) ∧
  (∃ f : Name → Name, Computable f ∧ ∀ i x, IsName i x → IsName (f i) (x*ω)) ∧
  Computes (fun x y => x-y) ∧
  (∃ f : Name → Name, Computable f ∧ ∀ i x, IsName i x → x ≠ 0 → IsName (f i) (ω^Ordinal.log ω x)) ∧
  ∃ f : Name → ℕ, Computable f ∧ ∀ i x, IsName i x → (f i = 0 ∧ x = 0 ∨ f i = 1 ∧ (∃ z, x = z+1) ∨ f i = 2 ∧ Order.IsSuccLimit x)
/-- The ordinals below H are closed under sum, product and power. No program on names is claimed for product and power. -/
def HeightClosed : Prop := ∀ x < H, ∀ y < H, x+y < H ∧ x*y < H ∧ x^y < H
/-- A partial recursive function that halts for two tapes of `OrdW`. Whenever it halts, on any two tapes, they and the answer are tapes of `OrdW`, and the answer has the
rank `op x y`, x and y the two ranks. -/
def OnTapes (op : O → O → O) : Prop := ∃ f : Tape × Tape →. Tape, Partrec f ∧ (∀ P Q, OrdW P → OrdW Q → (f (P,Q)).Dom) ∧
  ∀ P Q, ∀ R ∈ f (P,Q), OrdW P ∧ OrdW Q ∧ OrdW R ∧ ∃ x y, PlainRank P x ∧ PlainRank Q y ∧ PlainRank R (op x y)
/-- **Sum, product and power on tapes of `OrdW`.** -/
def TapesClosed : Prop := OnTapes (fun x y => x+y) ∧ OnTapes (fun x y => x*y) ∧ OnTapes (fun x y => x^y)

/-! ## 3. The sequences -/

/-- **y is the entry x[n].** For x = 0 it is 0, for a successor it is the predecessor. For the rank x of a tape P under rule 4 that is reached from the chain it is
the rank of call n of P. -/
def Entry (x : O) (n : ℕ) (y : O) : Prop :=
  x = 0 ∧ y = 0 ∨ x = y+1 ∨ ∃ P Q, InChain P ∧ rule P = 4 ∧ PlainRank P x ∧ call P n = some Q ∧ PlainRank Q y

/-- **For every x < H and every n there is exactly one entry**: it does not depend on the tape. It is below x, if x > 0. -/
def SeqOne : Prop := ∀ x < H, ∀ n, (∃! y, Entry x n y) ∧ ∀ y, Entry x n y → 0 < x → y < x
/-- **For a limit x < H the entries increase strictly, and x is their supremum.** A program finds a name of x[n] from a name of x and n. -/
def SeqKnown : Prop :=
  (∀ x < H, Order.IsSuccLimit x → (∀ m n y z, m < n → Entry x m y → Entry x n z → y < z) ∧ IsLUB {y | ∃ n, Entry x n y} x) ∧
  ∃ f : Name × ℕ → Name, Computable f ∧ ∀ i n x, IsName i x → ∃ y, Entry x n y ∧ IsName (f (i,n)) y
/-- **Bachmann's property**: x[n] < y < x implies x[n] ≤ y[m] for every m. -/
def Bachmann : Prop := ∀ x < H, ∀ y < x, ∀ n m z w, Entry x n z → z < y → Entry y m w → z ≤ w

/-- A tower of k letters ω with x on top. -/
noncomputable def tower : ℕ → O → O
  | 0, x => x
  | k+1, x => ω^tower k x
/-- **The entries with a formula**, N = 2^(n+1):
ω^(e+1)[n] = ω^e·N; (ω^ω)[n] = ω^N; ε₀[n] is a tower of N+1 letters ω; ε_x[n] = ε_(x[n]) for limits x < ω^ω, but ε_(ω^ω)[n] = ε_(ω^(N−1));
and (ω^e·q + y)[n] = ω^e·q + y[n] for a limit y < ω^(e+1). -/
def SeqFormulas : Prop :=
  (∀ (e : O) (n : ℕ), ω^(e+1) < H → Entry (ω^(e+1)) n (ω^e*((2^(n+1) : ℕ) : O))) ∧
  (∀ n : ℕ, Entry (ω^(ω:O)) n (ω^((2^(n+1) : ℕ) : O))) ∧
  (∀ n, Entry ε₀ n (tower (2^(n+1)+1) 1)) ∧
  (∀ x < ω^(ω:O), Order.IsSuccLimit x → ∀ (n : ℕ) (y : O), Entry x n y → Entry (ε_ x) n (ε_ y)) ∧
  (∀ n, Entry (ε_ (ω^(ω:O))) n (ε_ (ω^((2^(n+1)-1 : ℕ) : O)))) ∧
  ∀ (e q y : O) (n : ℕ) (z : O), ω^e*q+y < H → Order.IsSuccLimit y → y < ω^(e+1) → Entry y n z → Entry (ω^e*q+y) n (ω^e*q+z)

/-- **Rows and sequences**: if y < x, and some tape of rank y reached from the chain has at most 2^(n+1)+2 rows, then y ≤ x[n]. With a larger bound this
fails. (`LeastFor P y`: P is a shortest such tape of rank y; `LeastRows` says that it exists.) -/
def SeqRows : Prop := ∀ n b : ℕ, (∀ x < H, ∀ y < x, ∀ P z, LeastFor P y → P.length ≤ b → Entry x n z → y ≤ z) ↔ b ≤ 2^(n+1)+2

/-! ## 4. Hardy functions -/

/-- **h_x(n) = m**: h_0(n) = n; h_(x+1)(n) = h_x(n+1); h_x(n) = h_(x[n])(n) for a limit x. -/
inductive Hardy : O → ℕ → ℕ → Prop
  | zero (n : ℕ) : Hardy 0 n n
  | succ {x : O} {n m : ℕ} : Hardy x (n+1) m → Hardy (x+1) n m
  | limit {x y : O} {n m : ℕ} : Order.IsSuccLimit x → Entry x n y → Hardy y n m → Hardy x n m
/-- **For x < H this defines a function h_x**; it is strictly increasing; a program computes it from a name of x. -/
def HardyKnown : Prop :=
  (∀ x < H, ∀ n, ∃! m, Hardy x n m) ∧ (∀ x < H, ∀ n n' m m', n < n' → Hardy x n m → Hardy x n' m' → m < m') ∧
  ∃ f : Name × ℕ →. ℕ, Partrec f ∧ ∀ i n x, IsName i x → ∃ m ∈ f (i,n), Hardy x n m
/-- **The order of these functions**: if y < x, and some tape of rank y reached from the chain has at most 2^(n+1)+1 rows, then h_y(n) < h_x(n). With a larger bound this fails. -/
def HardyRows : Prop := ∀ n b : ℕ,
  (∀ x < H, ∀ y < x, ∀ P m m', LeastFor P y → P.length ≤ b → Hardy y n m → Hardy x n m' → m < m') ↔ b ≤ 2^(n+1)+1

/-! ## 5. The covering -/

/-- **A program decides the covering on `OrdW`**: it halts for two tapes of `OrdW`, and whenever it halts, on any two tapes, they are in `OrdW` and the answer is right. -/
def CoveringDecided : Prop := ∃ f : Tape × Tape →. Bool, Partrec f ∧ (∀ P Q, OrdW P → OrdW Q → (f (P,Q)).Dom) ∧
  ∀ P Q, ∀ b ∈ f (P,Q), OrdW P ∧ OrdW Q ∧ (b = true ↔ Covered P Q)

mutual
/-- `CovEps` without the clause that C covers ε₀. -/
inductive NarrowEps : Term → Eps → Prop
  | zero : NarrowEps .zero .C
  | same : NarrowEps (.one .C) .C
  | index {s t : Term} : NarrowTerm s t → NarrowEps s (.ix t)
  | ix {s t : Term} : NarrowTerm s t → NarrowEps (.one (.ix s)) (.ix t)
  | position {s t : Term} {n : ℕ} {p q : Eps} : NarrowEps s p → NarrowEps s (.val n p q t)
  | coefficient {s t : Term} {n : ℕ} {p q : Eps} : NarrowEps s q → NarrowEps s (.val n p q t)
  | amount {s t : Term} {n : ℕ} {p q : Eps} : NarrowTerm s t → NarrowEps s (.val n p q t)
  | ixVal {s t : Term} {n : ℕ} {p q : Eps} : NarrowTerm s t → NarrowEps (.one (.ix s)) (.val n p q t)
  | val {s t : Term} {m n : ℕ} {p q p' q' : Eps} : m ≤ n → NarrowEps (.one p') p → NarrowEps (.one q') q → NarrowTerm s t →
      NarrowEps (.one (.val m p' q' s)) (.val n p q t)
/-- `CovTerm` with `NarrowEps` in place of `CovEps`. -/
inductive NarrowTerm : Term → Term → Prop
  | zero : NarrowTerm .zero .zero
  | exponent {x y e r : Term} : NarrowTerm x e → NarrowTerm y r → NarrowTerm (x.append y) (.pow e r)
  | pow {d s e r : Term} : NarrowTerm d e → NarrowTerm s r → NarrowTerm (.pow d s) (.pow e r)
  | eps {x y r : Term} {a : Eps} : NarrowEps x a → NarrowTerm y r → NarrowTerm (x.append y) (.eps a r)
end
/-- **The narrow covering**: `Covered` without that clause. -/
def Narrow (P Q : Tape) : Prop := ∃ s t : Term, s.Normal ∧ t.Normal ∧ PlainRank P s.value ∧ PlainRank Q t.value ∧ NarrowTerm s t
/-- **It is contained in the covering, and is smaller**: a tape of rank ε₀ is covered by one of rank C, and not narrowly. On `OrdW` it is reflexive and transitive, two
tapes cover each other narrowly exactly if their ranks are equal, and in every infinite sequence a tape is covered narrowly by a later one. -/
def NarrowKnown : Prop :=
  (∀ P Q, Narrow P Q → Covered P Q) ∧ (∃ P Q, OrdW P ∧ OrdW Q ∧ PlainRank P ε₀ ∧ PlainRank Q C ∧ Covered P Q ∧ ¬ Narrow P Q) ∧
  (∀ P, OrdW P → Narrow P P) ∧ (∀ P Q R, OrdW P → OrdW Q → OrdW R → Narrow P Q → Narrow Q R → Narrow P R) ∧
  (∀ P Q x y, OrdW P → OrdW Q → PlainRank P x → PlainRank Q y → (Narrow P Q ∧ Narrow Q P ↔ x = y)) ∧
  ∀ P : ℕ → Tape, (∀ i, OrdW (P i)) → ∃ i j, i < j ∧ Narrow (P i) (P j)

/-! ## 6. The ranks of the recursive class -/

mutual
/-- No exponent f stands alone in it, at any depth. -/
def Pure : Expr → Prop
  | .C => True
  | .S _ p q c => Pure p ∧ Pure q ∧ PureSum c
def PureSum : Sums → Prop
  | .nil => True
  | .low _ _ => False
  | .high v _ r => Pure v ∧ PureSum r
end
mutual
/-- Wherever S_n(p,q,0) occurs in it, p and q are pure. -/
def Held : Expr → Prop
  | .C => True
  | .S _ p q c => Held p ∧ Held q ∧ HeldSum c ∧ (c = .nil → Pure p ∧ Pure q)
def HeldSum : Sums → Prop
  | .nil => True
  | .low _ r => HeldSum r
  | .high v _ r => Held v ∧ HeldSum r
end
/-- **"Attained"**: if all exponents of c are below ε₀, then c < ω^ω or c is a limit; otherwise the condition `HeldSum`. -/
def Attained (c : Sums) : Prop := c.Small ∧ (c.val < ω^(ω:O) ∨ Order.IsSuccLimit c.val) ∨ ¬ c.Small ∧ HeldSum c
/-- **The ranks of the recursive class** are the ε_c with a sum c as in `Sums.Index` that is attained. -/
def RanksOfClass : Prop := ∀ x : O, (∃ P, RecTape P ∧ PlainRank P x) ↔ ∃ c : Sums, c.Index ∧ Attained c ∧ x = ε_ c.val

/-! ## All together -/

def ArithResults : Prop := (NamesDecided ∧ NamesCompared ∧ NamesCanonical) ∧ (ArithKnown ∧ HeightClosed ∧ TapesClosed) ∧
  (SeqOne ∧ SeqKnown ∧ Bachmann ∧ SeqFormulas ∧ SeqRows) ∧ (HardyKnown ∧ HardyRows) ∧ (CoveringDecided ∧ NarrowKnown) ∧ RanksOfClass

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith
