import LogicUnity.CrossRepo.RoadCrossRootPlainMain
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.Data.ENat.Basic

/-! # Further main results, as statements

Statements only, no proofs, as in `RoadCrossRootPlainMain`: they depend only on mathlib and on definitions of the namespace `Plain`. All of them are proved in
`RoadCrossRootPlainMoreProof` (`moreResults`); `RoadCrossRootPlainMore{Rows,Least,Class,Cover}` hold the agreement with the library.

1. `TreeTheorem`: the theorem on finite trees with labels at the edges.
2. `EmbedsRank`, `EmbedsWqo`, `RowOrder`: the order read from the rows.
3. `LeastRows`, `LeastComputed`: the tapes with the least number of rows among those reached from the chain.
4. `CanonKnown`, `ShortestKnown`, `ShortestLow`: canonical and shortest tapes of the recursive class.
5. `CoveringKnown`: the covering on `OrdW`.
6. `OutsideKnown`, `FarKnown`: tapes with known ranks outside `OrdA`.

`f : Tape → Option Tape` with `Computable f` is a program that halts on every input; the answer `none` means "no". -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore

open PlainMain
open scoped Ordinal
open Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. Trees

A finite ordered tree with the nodes 0, …, n is given by the depths e(0), …, e(n) of its nodes, in the order in which one meets them if one always visits a node before
its children, and the children from left to right. The label l(i) belongs to the edge from the parent of i to i. -/

/-- Node 0 is the root, and a node is at most one deeper than the node before it. -/
structure IsTree (e : ℕ → ℕ) (n : ℕ) : Prop where
  root : ∀ i, 1 ≤ i → i ≤ n → e 0 < e i
  one : ∀ i, i+1 ≤ n → e (i+1) ≤ e i + 1
/-- z is a proper ancestor of i. -/
def Ancestor (e : ℕ → ℕ) (z i : ℕ) : Prop := z < i ∧ ∀ r, z < r → r ≤ i → e z < e r
/-- z is the parent of i. -/
def Parent (e : ℕ → ℕ) (z i : ℕ) : Prop := Ancestor e z i ∧ e i = e z + 1

/-- **f maps the first tree into the second**: the root to the root, in the order of the nodes, and the parent of i to a proper ancestor of f(i); all labels on the way
from there to f(i) are at least the label of i. -/
structure TreeMap (e : ℕ → ℕ) (l : ℕ → ℕ∞) (n : ℕ) (e' : ℕ → ℕ) (l' : ℕ → ℕ∞) (n' : ℕ) (f : ℕ → ℕ) : Prop where
  root : f 0 = 0
  mono : ∀ i j, i < j → j ≤ n → f i < f j
  le : ∀ i ≤ n, f i ≤ n'
  anc : ∀ z i, i ≤ n → Parent e z i → Ancestor e' (f z) (f i)
  label : ∀ i, 1 ≤ i → i ≤ n → l i ≤ l' (f i)
  gap : ∀ z i, i ≤ n → Parent e z i → ∀ r, f z < r → Ancestor e' r (f i) → l i ≤ l' r

/-- **The tree theorem.** In every infinite sequence of finite ordered trees with labels in ℕ ∪ {∞} an earlier tree maps into a later one. -/
def TreeTheorem : Prop := ∀ (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → ℕ∞) (n : ℕ → ℕ), (∀ t, IsTree (e t) (n t)) →
  ∃ s t f, s < t ∧ TreeMap (e s) (l s) (n s) (e t) (l t) (n t) f

/-! ## 2. The order read from the rows (section 5 and appendix F of the exposition)

The definitions are made for the tapes reached from the chain. Their rows from the third on have only the forms
`R = (0,1,2,j,j+1)/2`, `N = (0,1,2,a,j,j+1)/3`, `S = (0 or 3, …, t,a,j,j+1)/3` with 6 entries and t > 2, `K = (·,a,j,j+1)/1`, `F = (·,·,a,j,j+1)/2` with a > 2,
and `V = (·,·,·,·,a,j,j+1)/3`. -/

/-- The row to which row i points: the third entry from the end. -/
def goal (P : Tape) (i : ℕ) : ℕ := fromEnd (row P i).1 3
/-- The kind of row i: 0 for `R`, `N`, `S`; 1 for `K`, `F`; 2 for `V`. -/
def kind (P : Tape) (i : ℕ) : ℕ :=
  if (row P i).2 = 1 ∨ (row P i).2 = 2 ∧ (row P i).1.getD 2 0 ≠ 2 then 1 else if (row P i).1.length = 7 then 2 else 0
/-- The level of row i: 0 for `R`, 1 for `N`; for `S` let y be the row to which row t points, t the third entry; then it is one more than the level of y. For the other
forms it is 0. -/
def level (P : Tape) (i : ℕ) : ℕ :=
  if kind P i ≠ 0 ∨ (row P i).2 = 2 then 0
  else if (row P i).1.getD 2 0 = 2 then 1
  else if _ : goal P ((row P i).1.getD 2 0) < i then level P (goal P ((row P i).1.getD 2 0)) + 1 else 0
termination_by i
/-- The form of row i of P is at most that of row j of Q: first the kinds are compared, then the levels. -/
def FormLe (P : Tape) (i : ℕ) (Q : Tape) (j : ℕ) : Prop := kind P i < kind Q j ∨ kind P i = kind Q j ∧ level P i ≤ level Q j

/-- **P embeds in Q**: there is an increasing map f of the rows from row 2 on, with f(2) = 2. The form of a row is at most that of its image. The row to which row i
points goes to a row that is reached from f(i) in k ≥ 1 steps, if one goes from each row to the one to which it points; the rows between them have at least the form of row i. -/
def Embeds (P Q : Tape) : Prop := ∃ f : ℕ → ℕ, f 2 = 2 ∧ (∀ i j, 2 ≤ i → i < j → j ≤ P.length → f i < f j) ∧ (∀ i, 2 ≤ i → i ≤ P.length → f i ≤ Q.length) ∧
  ∀ i, 3 ≤ i → i ≤ P.length → FormLe P i Q (f i) ∧
    ∃ k ≥ 1, (goal Q)^[k] (f i) = f (goal P i) ∧ ∀ j, 1 ≤ j → j < k → 3 ≤ (goal Q)^[j] (f i) ∧ FormLe P i Q ((goal Q)^[j] (f i))
/-- Q has no row of the form `V`. -/
def NoV (Q : Tape) : Prop := ∀ i, 3 ≤ i → i ≤ Q.length → kind Q i ≠ 2

/-- **If P embeds in Q, the rank of P is at most that of Q**, for tapes reached from the chain, the rank of P below C, and no row `V` in P or none in Q. -/
def EmbedsRank : Prop := ∀ P Q x y, InChain P → InChain Q → PlainRank P x → PlainRank Q y → x < C → NoV P ∨ NoV Q → Embeds P Q → x ≤ y
/-- The condition on the rows `V` is needed. -/
def EmbedsNeedsNoV : Prop := ∃ P Q x y, InChain P ∧ InChain Q ∧ PlainRank P x ∧ PlainRank Q y ∧ x < C ∧ Embeds P Q ∧ y < x
/-- **In every infinite sequence** of tapes reached from the chain an earlier one embeds in a later one. Here rows `V` and all ranks are allowed. -/
def EmbedsWqo : Prop := ∀ P : ℕ → Tape, (∀ i, InChain (P i)) → ∃ i j, i < j ∧ Embeds (P i) (P j)

/-! ## 3. The least number of rows among the tapes reached from the chain -/

/-- A proper beginning, with at least two rows, of a tape reached from the chain. -/
def Beginning (P : Tape) : Prop := 2 ≤ P.length ∧ ∃ W, InChain W ∧ P <+: W ∧ P ≠ W
/-- P is reached from the chain, has the rank x, and no other such tape has fewer rows. -/
def LeastFor (P : Tape) (x : O) : Prop := InChain P ∧ PlainRank P x ∧ ∀ Q, InChain Q → PlainRank Q x → P.length ≤ Q.length

/-- **For every x < H exactly one proper beginning has the rank x**; it is itself reached from the chain, and no tape with this rank reached from the chain has fewer rows. -/
def LeastRows : Prop := (∀ x < H, ∃! P, Beginning P ∧ PlainRank P x) ∧ ∀ P x, Beginning P → PlainRank P x → LeastFor P x
/-- **A partial recursive function computes this tape** from any tape of `OrdK`. Whenever it halts, on any tape, the answer is right. -/
def LeastComputed : Prop := ∃ f : Tape →. Tape, Partrec f ∧ (∀ P, OrdK P → (f P).Dom) ∧
  ∀ P, ∀ Q ∈ f P, Valid P ∧ ∃ x, PlainRank P x ∧ Beginning Q ∧ PlainRank Q x

/-- The order on ordinals that is read from the rows of these tapes. -/
def RowLe (x y : O) : Prop := ∃ P Q, Beginning P ∧ PlainRank P x ∧ Beginning Q ∧ PlainRank Q y ∧ Embeds P Q
/-- **Below C it is a partial order, contained in the order of the ordinals, and a well-quasi-order.** The tapes in question have no row `V`. -/
def RowOrder : Prop :=
  (∀ P, ∀ x < C, Beginning P → PlainRank P x → NoV P) ∧
  (∀ x < C, RowLe x x) ∧ (∀ x < C, ∀ y < C, RowLe x y → RowLe y x → x = y) ∧ (∀ x < C, ∀ y < C, ∀ z < C, RowLe x y → RowLe y z → RowLe x z) ∧
  (∀ x < C, ∀ y < C, RowLe x y → x ≤ y) ∧ WellQuasiOrdered fun x y : Set.Iio C => RowLe x y

/-! ## 4. Canonical and shortest tapes of the recursive class (section 2 and appendix B.1)

Ordinals below ε₀ are written as `NONote` of mathlib, the Cantor normal forms; `f.repr` is the ordinal. -/

/-- A tape of the recursive class. -/
def RecTape (P : Tape) : Prop := ∃ U, RecBlock U ∧ P = stem ++ U

/-- The value number c, counted from 0, of the function G above p. -/
noncomputable def above (G : O → O) (p c : O) : O := G (sInf {o | p < G o} + c)

mutual
/-- **Expressions**: C, and S_n(p,q,c). -/
inductive Expr
  | C
  | S (n : ℕ) (p q : Expr) (c : Sums)
/-- **Sums** of powers of ω: 0; ω^f + r with f < ε₀; ω^(v+f) + r with an expression v and f < ε₀. -/
inductive Sums
  | nil
  | low (f : NONote) (r : Sums)
  | high (v : Expr) (f : NONote) (r : Sums)
end
mutual
/-- The value of an expression: S_n(p,q,c) is the value number c of F_n[p,q] above p. -/
noncomputable def Expr.val : Expr → O
  | .C => Plain.C
  | .S n p q c => above (veb (fam n) p.val q.val) p.val c.val
/-- The value of a sum. -/
noncomputable def Sums.val : Sums → O
  | .nil => 0
  | .low f r => ω^f.repr + r.val
  | .high v f r => ω^(v.val+f.repr) + r.val
end
/-- The first exponent of the sum, if there is one, is at most b. -/
def Sums.FirstLe (b : O) : Sums → Prop
  | .nil => True
  | .low f _ => f.repr ≤ b
  | .high v f _ => v.val+f.repr ≤ b
mutual
/-- **Well formed**, with all numbers n at least m: they do not decrease from outside to inside; the values of q and c are smaller than that of S_n(p,q,c). -/
def Expr.Ok : Expr → ℕ → Prop
  | .C, _ => True
  | .S n p q c, m => m ≤ n ∧ p.Ok n ∧ q.Ok n ∧ c.Ok n ∧ q.val < (Expr.S n p q c).val ∧ c.val < (Expr.S n p q c).val
/-- The exponents do not increase, and an exponent f alone is not 0. -/
def Sums.Ok : Sums → ℕ → Prop
  | .nil, _ => True
  | .low f r, m => 0 < f.repr ∧ r.FirstLe f.repr ∧ r.Ok m
  | .high v f r, m => v.Ok m ∧ r.FirstLe (v.val+f.repr) ∧ r.Ok m
end
/-- All exponents are below ε₀, and they do not increase; here 0 is allowed. -/
def Sums.Small : Sums → Prop
  | .nil => True
  | .low f r => r.FirstLe f.repr ∧ r.Small
  | .high _ _ _ => False
/-- **The sum c of a description ε_c**: either all exponents are below ε₀, or c is well formed and its first exponent is not. -/
def Sums.Index : Sums → Prop
  | .high v f r => (Sums.high v f r).Ok 0
  | c => c.Small

/-- The rows for x·y, if U and V are those for x and y. -/
def mul (U V : Tape) : Tape := U ++ place 3 (next U) V
/-- x^m. -/
def power (U : Tape) : ℕ → Tape
  | 0 => []
  | m+1 => mul (power U m) U
/-- **The rows for ω^f**, f in Cantor normal form: for f = ω^g·m + r those for (ω^(ω^g))^m · ω^r. The row `(0,1,2,3,4,5)/3` alone stands for ω, and V placed over 4
after it for ω^y. -/
def omegaPower : ONote → Tape
  | .zero => []
  | .oadd g m r => mul (power (([0,1,2,3,4,5],3) :: place 4 5 (omegaPower g)) m) (omegaPower r)
/-- U, then the jump J, then V placed over the row number of the jump. -/
def withJump (J : ℕ → Tape) (U V : Tape) : Tape := U ++ J (next U) ++ place (next U) (next U + (J (next U)).length) V
mutual
/-- **The rows of an expression.** For C the five rows after the stem in the tape of C; for S_n(p,q,c) those of p, the jump, and then the letters of c. -/
def Expr.rows : Expr → Tape
  | .C => eight.drop 3
  | .S n p q c => c.after (jump n p.rows q.rows) (p.rows ++ jump n p.rows q.rows (next p.rows))
/-- One more jump J for every summand ω^e of the sum, with the rows for ω^e placed over it. -/
def Sums.after (J : ℕ → Tape) (U : Tape) : Sums → Tape
  | .nil => U
  | .low f r => r.after J (withJump J U (omegaPower f.1))
  | .high v f r => r.after J (withJump J U (mul v.rows (omegaPower f.1)))
end
/-- The block of ε₀: `(0,1,2,3,4,5)/3` and the ε-jump. -/
def epsZero : Tape := ([0,1,2,3,4,5],3) :: epsJump 5
/-- **The canonical tape for ε_c.** -/
def canonicalTape (c : Sums) : Tape := stem ++ c.after epsJump epsZero

/-- **Canonical tapes.** A program answers exactly on the tapes P of the recursive class. The rank of P is ε_c for exactly one sum c as above, and the answer is the
canonical tape for ε_c. It is a tape of the class with the same rank. So two tapes of the class have the same rank exactly if their canonical tapes are equal. -/
def CanonKnown : Prop := ∃ f : Tape → Option Tape, Computable f ∧
  (∀ P, (f P).isSome ↔ RecTape P) ∧
  (∀ P, RecTape P → ∃! c : Sums, c.Index ∧ PlainRank P (ε_ c.val)) ∧
  (∀ P Q, f P = some Q → ∃ c : Sums, c.Index ∧ PlainRank P (ε_ c.val) ∧ Q = canonicalTape c) ∧
  (∀ P Q, f P = some Q → RecTape Q ∧ ∃ x, PlainRank P x ∧ PlainRank Q x) ∧
  ∀ P P' Q Q' x x', f P = some Q → f P' = some Q' → PlainRank P x → PlainRank P' x' → (x = x' ↔ Q = Q')
/-- For every sum c as above the canonical tape is valid and has the rank ε_c, also if the class has no tape of this rank. -/
def CanonRank : Prop := ∀ c : Sums, c.Index → Valid (canonicalTape c) ∧ PlainRank (canonicalTape c) (ε_ c.val)
/-- **Shortest tapes in the class.** A program answers exactly on the tapes P of the class, with a tape of the class that has the rank of P; no tape *of the class* with this
rank has fewer rows. -/
def ShortestKnown : Prop := ∃ f : Tape → Option Tape, Computable f ∧ (∀ P, (f P).isSome ↔ RecTape P) ∧
  ∀ P Q, f P = some Q → RecTape Q ∧ ∃ x, PlainRank P x ∧ PlainRank Q x ∧ ∀ R, RecTape R → PlainRank R x → Q.length ≤ R.length
/-- **The least number for ε_x, x = ω^a₁ + … + ω^a_k** with natural numbers a₁ ≥ … ≥ a_k: in the class it is 6 + (a₁+2) + … + (a_k+2). -/
def ShortestLow : Prop := ∀ a : List ℕ, a.Pairwise (· ≥ ·) → IsLeast {m | ∃ P, RecTape P ∧ PlainRank P (ε_ (a.map fun i : ℕ => (ω:O)^(i:O)).sum) ∧ P.length = m}
  (6 + (a.map fun i => i+2).sum)

/-! ## 5. The covering (section 4 and appendix D) -/

mutual
/-- Epsilon numbers: C, ε_t, and the value number t of F_n[p,q] above p. -/
inductive Eps
  | C
  | ix (t : Term)
  | val (n : ℕ) (p q : Eps) (t : Term)
/-- Terms: 0; ω^e + r; a + r with an epsilon number a. -/
inductive Term
  | zero
  | pow (e r : Term)
  | eps (a : Eps) (r : Term)
end
mutual
noncomputable def Eps.value : Eps → O
  | .C => Plain.C
  | .ix t => ε_ t.value
  | .val n p q t => above (veb (fam n) p.value q.value) p.value t.value
noncomputable def Term.value : Term → O
  | .zero => 0
  | .pow e r => ω^e.value + r.value
  | .eps a r => a.value + r.value
end
mutual
/-- Normal: no fixed point as an index; p is at least C; q and t are smaller than the value. -/
def Eps.Normal : Eps → Prop
  | .C => True
  | .ix t => t.Normal ∧ ε_ t.value ≠ t.value
  | .val n p q t => p.Normal ∧ q.Normal ∧ t.Normal ∧ Plain.C ≤ p.value ∧ q.value < (Eps.val n p q t).value ∧ t.value < (Eps.val n p q t).value
/-- Normal: the summands do not increase, and an epsilon number is not written as a power. -/
def Term.Normal : Term → Prop
  | .zero => True
  | .pow e r => e.Normal ∧ r.Normal ∧ r.value < ω^(e.value+1) ∧ ω^e.value ≠ e.value
  | .eps a r => a.Normal ∧ r.Normal ∧ r.value < ω^(a.value+1)
end
/-- The sum of two terms, written one after the other. -/
def Term.append : Term → Term → Term
  | .zero, t => t
  | .pow e r, t => .pow e (r.append t)
  | .eps a r, t => .eps a (r.append t)
/-- The epsilon number a as a term. -/
abbrev Term.one (a : Eps) : Term := .eps a .zero

mutual
/-- **The term s is covered by the epsilon number a.** -/
inductive CovEps : Term → Eps → Prop
  | zero : CovEps .zero .C
  | same : CovEps (.one .C) .C
  | first : CovEps (.one (.ix .zero)) .C
  | index {s t : Term} : CovTerm s t → CovEps s (.ix t)
  | ix {s t : Term} : CovTerm s t → CovEps (.one (.ix s)) (.ix t)
  | position {s t : Term} {n : ℕ} {p q : Eps} : CovEps s p → CovEps s (.val n p q t)
  | coefficient {s t : Term} {n : ℕ} {p q : Eps} : CovEps s q → CovEps s (.val n p q t)
  | amount {s t : Term} {n : ℕ} {p q : Eps} : CovTerm s t → CovEps s (.val n p q t)
  | ixVal {s t : Term} {n : ℕ} {p q : Eps} : CovTerm s t → CovEps (.one (.ix s)) (.val n p q t)
  | val {s t : Term} {m n : ℕ} {p q p' q' : Eps} : m ≤ n → CovEps (.one p') p → CovEps (.one q') q → CovTerm s t →
      CovEps (.one (.val m p' q' s)) (.val n p q t)
/-- **The term s is covered by the term t.** The summands of s are distributed, in their order, over those of t. Those at ω^e are covered by the exponent e, or there is one
of them, ω^d, and d is covered by e; those at an epsilon number are covered by it. -/
inductive CovTerm : Term → Term → Prop
  | zero : CovTerm .zero .zero
  | exponent {x y e r : Term} : CovTerm x e → CovTerm y r → CovTerm (x.append y) (.pow e r)
  | pow {d s e r : Term} : CovTerm d e → CovTerm s r → CovTerm (.pow d s) (.pow e r)
  | eps {x y r : Term} {a : Eps} : CovEps x a → CovTerm y r → CovTerm (x.append y) (.eps a r)
end

/-- **P is covered by Q**: the normal terms of the ranks cover each other in this way. -/
def Covered (P Q : Tape) : Prop := ∃ s t : Term, s.Normal ∧ t.Normal ∧ PlainRank P s.value ∧ PlainRank Q t.value ∧ CovTerm s t

/-- **The covering on `OrdW`**, and so on its part `OrdP`: every rank has exactly one normal term; the relation is reflexive and transitive; it implies that the rank of P is at
most that of Q, and it holds in both directions exactly if the ranks are equal; in every infinite sequence a tape is covered by a later one. -/
def CoveringKnown : Prop :=
  (∀ P, OrdW P → ∃! t : Term, t.Normal ∧ PlainRank P t.value) ∧
  (∀ P, OrdW P → Covered P P) ∧ (∀ P Q R, OrdW P → OrdW Q → OrdW R → Covered P Q → Covered Q R → Covered P R) ∧
  (∀ P Q x y, OrdW P → OrdW Q → PlainRank P x → PlainRank Q y → (Covered P Q → x ≤ y) ∧ (Covered P Q ∧ Covered Q P ↔ x = y)) ∧
  ∀ P : ℕ → Tape, (∀ i, OrdW (P i)) → ∃ i j, i < j ∧ Covered (P i) (P j)

/-! ## 6. Tapes with known ranks outside `OrdA` -/

/-- A tape with 7 rows. -/
def seven : Tape := stem ++ [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([4,5,6,7],1),([3,4,7,8],1)]
/-- **Three valid tapes outside `OrdA` with known ranks**: `seven`, the same with one more row, and a tape with 13 rows that is reached by calls from a tape of `OrdW`. -/
def OutsideKnown : Prop :=
  (Valid seven ∧ ¬ OrdA seven ∧ PlainRank seven (ω^(ω^3))) ∧
  (Valid (seven ++ [([0,1,2,7,8,9],3)]) ∧ ¬ OrdA (seven ++ [([0,1,2,7,8,9],3)]) ∧ PlainRank (seven ++ [([0,1,2,7,8,9],3)]) ε₀) ∧
  ∃ P Q, OrdW P ∧ Reached P Q ∧ ¬ OrdA Q ∧ Q.length = 13 ∧ PlainRank Q (ε_ (C+2))

/-- **The tapes reached by calls from `OrdA`.** -/
def Far (P : Tape) : Prop := ∃ Q, OrdA Q ∧ Reached Q P
/-- They are more than those of `OrdA`; they are valid and have ranks, the same ones; they are closed under calls and recursively enumerable. -/
def FarKnown : Prop := (∀ P, OrdA P → Far P) ∧ (∃ P, Far P ∧ ¬ OrdA P) ∧ (∀ P, Far P → Valid P ∧ ∃ x < H, PlainRank P x) ∧
  (∀ x < H, ∃ P, Far P ∧ PlainRank P x) ∧ (∀ P Q i, Far P → call P i = some Q → Far Q) ∧ REPred Far

/-! ## All together -/

def MoreResults : Prop := TreeTheorem ∧ (EmbedsRank ∧ EmbedsNeedsNoV ∧ EmbedsWqo) ∧ (LeastRows ∧ LeastComputed ∧ RowOrder) ∧
  (CanonKnown ∧ CanonRank ∧ ShortestKnown ∧ ShortestLow) ∧ CoveringKnown ∧ OutsideKnown ∧ FarKnown

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
