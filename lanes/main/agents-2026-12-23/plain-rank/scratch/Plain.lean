import LogicUnity.CrossRepo.RawValidCallOrder

/-! # The rank as worded in section 1 of the exposition

This file writes the text of `lanes/main/cross-root/EXPOSITION.md`, section 1, line by line as definitions,
without the operations of the library (`Raw.copied`, `Raw.fullcomp`, `Raw.M`, `Raw.E`, `HasRankRaw`).
The agreement with the library is proved in `RoadCrossRootPlainRank`. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

/-! ## Tapes -/

/-- A row: a list of numbers, and its step. -/
abbrev Row := List ℕ × ℕ

/-- A tape: a list of rows. -/
abbrev Tape := List Row

/-- Row `i` of a tape; the rows are numbered from 1. -/
def row (P : Tape) (i : ℕ) : Row := P.getD (i - 1) ([], 0)

/-- The `k`-th entry from the end; the last entry has `k = 1`. -/
def fromEnd (t : List ℕ) (k : ℕ) : ℕ := t.getD (t.length - k) 0

/-- The tape with two rows. -/
def two : Tape := [([0,1,2],1),([0,1,2,3],1)]

/-- Length 2l+1 has step l, length 4 has step 1, and an even length 2l > 4 has step l or l-1. -/
def StepFits (n s : ℕ) : Prop :=
  (∃ l, n = 2*l+1 ∧ s = l) ∨ (n = 4 ∧ s = 1) ∨ (∃ l, n = 2*l ∧ 2*l > 4 ∧ (s = l ∨ s = l-1))

/-- **Valid tapes.** -/
structure Valid (P : Tape) : Prop where
  /-- It begins with the rows `(0,1,2)(0,1,2,3)`, both with step 1. -/
  start : two <+: P
  /-- Each row is strictly increasing. -/
  increasing : ∀ i, 1 ≤ i → i ≤ P.length → (row P i).1.Pairwise (· < ·)
  /-- Row `i` has at least three entries … -/
  three : ∀ i, 1 ≤ i → i ≤ P.length → 3 ≤ (row P i).1.length
  /-- … and ends in `i, i+1`. -/
  ends : ∀ i, 1 ≤ i → i ≤ P.length → [i,i+1] <:+ (row P i).1
  /-- The step fits the length. -/
  step : ∀ i, 1 ≤ i → i ≤ P.length → StepFits (row P i).1.length (row P i).2

/-! ## Copying -/

/-- The new name of the entry `x`, where `a` is the entry of `t` at the place `l+2` from the end. -/
def rename (t : List ℕ) (l a x : ℕ) : Option ℕ :=
  if x ≥ a then some (x + (fromEnd t 2 - a))
  else if x < t.headD 0 then some x
  else if x ∈ t then some (t.getD (t.idxOf x + l) 0)
  else none

/-- A copy of a row: every entry is renamed, the step is kept. -/
def copyRow (t : List ℕ) (l a : ℕ) (r : Row) : Option Row :=
  (r.1.mapM (rename t l a)).map fun s => (s, r.2)

/-- **Copying.** The last row `t` is removed and copies of the rows `a, a+1, …, b-1` are appended; `none` if the last row cannot be copied. -/
def copy (P : Tape) : Option Tape :=
  let (t,l) := row P P.length
  let a := fromEnd t (l+2)
  let b := fromEnd t (l+1)
  if a = 0 then none
  else (((List.range' a (b-a)).map (row P)).mapM (copyRow t l a)).map fun C => P.dropLast ++ C

/-! ## Completing -/

/-- The numbers met after `x` and before the first number `≤ p`, in increasing order, when one goes from `x` to the third entry from the end of row `x`.
(The condition `y < x` holds on every valid tape; it is there for the recursion to be accepted.) -/
def met (P : Tape) (p x : ℕ) : List ℕ :=
  let y := fromEnd (row P x).1 3
  if _ : p < y ∧ y < x then met P p y ++ [y] else []
termination_by x

/-- **Completing row `i`.** `List.range' i n` is the list `i, …, i+n-1`. -/
def complete (P : Tape) (i : ℕ) : Tape :=
  let (t,l) := row P i
  let A := t.take l
  let M := (t.drop l).take (l-1)
  let T := met P (t.getD (l-1) 0) (t.getD l 0)
  let u := T.length
  if T = [] then P else
    P.take (i-1)
    ++ (List.range' 1 u).map (fun r => (A ++ T.take r ++ M ++ List.range' i (r+1), l+r))
    ++ [(A ++ T ++ M ++ List.range' i (u+2), l+u)]
    ++ (P.drop i).map (fun r => (r.1.map fun x => if x > i then x+u else x, r.2))

/-- Every row of odd length greater than 3 is completed, from the last such row to the first. -/
def completeAll (P : Tape) : Tape :=
  ((List.range' 1 P.length).reverse.filter fun i => (row P i).1.length % 2 = 1 ∧ (row P i).1.length > 3).foldl complete P

/-! ## Rank -/

/-- `m` times: append the row `(a, n+1, n+2)`, where `n` is the present number of rows, and copy. -/
def expand (a : ℕ) : ℕ → Tape → Option Tape
  | 0, P => some P
  | m+1, P => (copy (P ++ [([a, P.length+1, P.length+2], 1)])).bind (expand a m)

/-- The number of the first rule that applies. -/
def rule (P : Tape) : ℕ :=
  let (t,l) := row P P.length
  if P.length = 2 then 1
  else if copy P = none then 2
  else if t.take 3 = [0,1,2] ∧ t.length = 5 then 3
  else if t.take 3 = [0,1,2] ∧ t.length = 6 ∧ l = 3 then 4
  else 5

/-- **Rank.** The five rules. -/
inductive PlainRank : Tape → Ordinal.{0} → Prop
  /-- 1. The tape with two rows has rank 0. -/
  | rule1 {P} : rule P = 1 → PlainRank P 0
  /-- 2. The rank of `P` without the last row. -/
  | rule2 {P x} : rule P = 2 → PlainRank P.dropLast x → PlainRank P x
  /-- 3. The rank of `P` without the last row, plus 1. -/
  | rule3 {P x} : rule P = 3 → PlainRank P.dropLast x → PlainRank P (x+1)
  /-- 4. The supremum over `m ≥ 1` of the ranks of the tapes after `m` rounds; `a` is the fourth entry of the last row. -/
  | rule4 {P x} (Q : ℕ → Tape) (y : ℕ → Ordinal.{0}) : rule P = 4 →
      (∀ m ≥ 1, expand ((row P P.length).1.getD 3 0) m P.dropLast = some (Q m)) →
      (∀ m ≥ 1, PlainRank (Q m) (y m)) → IsLUB (y '' {m | m ≥ 1}) x → PlainRank P x
  /-- 5. Copy, complete, and take the rank of the result. -/
  | rule5 {P Q x} : rule P = 5 → copy P = some Q → PlainRank (completeAll Q) x → PlainRank P x

/-- **The calls of a tape.** Under rule 4 call `i` is the tape for `m = i+1`; otherwise there is only call 0. -/
def call (P : Tape) (i : ℕ) : Option Tape :=
  match rule P with
  | 1 => none
  | 4 => expand ((row P P.length).1.getD 3 0) (i+1) P.dropLast
  | 5 => if i = 0 then (copy P).map completeAll else none
  | _ => if i = 0 then some P.dropLast else none

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
