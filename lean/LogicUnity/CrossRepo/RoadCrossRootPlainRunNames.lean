import LogicUnity.CrossRepo.RoadCrossRootPlainRun

/-! # Parts, the natural sum, and numbers of names, as statements

Statements only, no proofs, as in `RoadCrossRootPlainMain` and the modules after it: they depend only on mathlib and on definitions of the namespace `Plain`. They belong to
section 5 of the exposition and to appendix F. Proofs: `RoadCrossRootPlainRunNamesProof` (`countResults`).

1. `Parts`, `NatSum`: the powers of ω whose sum is x, and the natural sum. `PartsKnown`, `NatSumKnown`, `LeftKnown`: programs on names.
2. `RowsFirst`, `RowsSum`, `RowsTop`, `RowsSeq`: the least number of rows, for 0, x+1, sums and sequences.
3. `count x k`: the number of ordinals below x that need k rows. `CountGrowth`: how it grows, with C as the border. `CountSmall`: bounds and first values.
4. `Play`: several tapes with one counter. `PlayGreatest`: the greatest end is given by the Hardy function of the natural sum. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainCount

open PlainMain PlainMore PlainArith
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}

/-! ## 1. Parts and the natural sum -/

/-- **The parts of x**: a non-increasing list of powers of ω with the sum x. For x = 0 it is empty. -/
def Parts (l : List O) (x : O) : Prop := l.Pairwise (fun a b => b ≤ a) ∧ (∀ p ∈ l, ∃ e : O, p = ω^e) ∧ l.sum = x
/-- **z is the natural sum of x and y**: its parts are the parts of x and of y together. -/
def NatSum (x y z : O) : Prop := ∃ l m n, Parts l x ∧ Parts m y ∧ Parts n z ∧ n.Perm (l ++ m)

/-- **Every x < H has exactly one list of parts**, and a program takes a name of x to a list of names of the parts, in this order. -/
def PartsKnown : Prop := (∀ x < H, ∃! l, Parts l x) ∧
  ∃ f : Name → List Name, Computable f ∧ ∀ i x, IsName i x → ∃ l, Parts l x ∧ List.Forall₂ IsName (f i) l
/-- **Any x, y < H have exactly one natural sum**, it is below H, and a program computes it on names. -/
def NatSumKnown : Prop := (∀ x < H, ∀ y < H, (∃! z, NatSum x y z) ∧ ∀ z, NatSum x y z → z < H) ∧
  ∃ f : Name × Name → Name, Computable f ∧ ∀ i j x y, IsName i x → IsName j y → ∃ z, NatSum x y z ∧ IsName (f (i,j)) z
/-- **From the left**: programs for ω·x and n·x, and for the division by ω and by n > 0, with the remainder as a number. -/
def LeftKnown : Prop :=
  (∃ f : Name → Name, Computable f ∧ ∀ i x, IsName i x → IsName (f i) (ω*x)) ∧
  (∃ f : Name × ℕ → Name, Computable f ∧ ∀ i n x, IsName i x → IsName (f (i,n)) ((n:O)*x)) ∧
  (∃ f : Name → Name × ℕ, Computable f ∧ ∀ i x, IsName i x → ∃ y, IsName (f i).1 y ∧ x = ω*y + ((f i).2 : O)) ∧
  ∃ f : Name × ℕ → Name × ℕ, Computable f ∧ ∀ i n x, IsName i x → 0 < n → ∃ y, IsName (f (i,n)).1 y ∧ x = (n:O)*y + ((f (i,n)).2 : O) ∧ (f (i,n)).2 < n

/-! ## 2. The least number of rows -/

/-- **`Rows x k`**: k is the least number of rows of a tape of rank x that is reached from the chain. For every x < H there is exactly one such k (`LeastRows`). -/
def Rows (x : O) (k : ℕ) : Prop := ∃ P, LeastFor P x ∧ P.length = k
/-- 0 needs two rows, and x+1 needs one row more than x. For every k only finitely many ordinals need k rows, and for k ≥ 2 at least one does. -/
def RowsFirst : Prop := Rows 0 2 ∧ (∀ (x : O) (k : ℕ), Rows x k → Rows (x+1) (k+1)) ∧ (∀ k, {x : O | Rows x k}.Finite) ∧ ∀ k ≥ 2, ∃ x, Rows x k
/-- **Sums**: x+y needs at most as many rows as x and y together, less 2; and exactly so many if no part of x is smaller than a part of y. -/
def RowsSum : Prop := ∀ (x y : O) (a b c : ℕ), Rows x a → Rows y b → Rows (x+y) c →
  c + 2 ≤ a + b ∧ ((∀ l m, Parts l x → Parts m y → ∀ p ∈ l, ∀ q ∈ m, q ≤ p) → c + 2 = a + b)
/-- **The largest ordinal that needs at most k rows** is the rank of the first k rows of any T_n that has so many. -/
def RowsTop : Prop := ∀ (n k : ℕ) (x : O), 2 ≤ k → k ≤ (T n).length → PlainRank ((T n).take k) x → IsGreatest {y | ∃ j ≤ k, Rows y j} x
/-- **The entries of the sequences**: for a limit x < H the entry y = x[n] is the largest ordinal below x that needs at most as many rows as y. -/
def RowsSeq : Prop := ∀ (x y : O) (n k : ℕ), x < H → Order.IsSuccLimit x → Entry x n y → Rows y k → IsGreatest {z | z < x ∧ ∃ j ≤ k, Rows z j} y

/-! ## 3. How many ordinals need k rows -/

/-- **`count x k`** is the number of ordinals below x that need k rows. (`Set.ncard`; the set is finite by `RowsFirst`.) -/
noncomputable def count (x : O) (k : ℕ) : ℕ := {u : O | u < x ∧ Rows u k}.ncard
/-- **C is the border.** If x < C, there is a number a with count x k ≤ a^k for all k; if x ≥ C, there is none, and k^k ≤ (count x k)^2604 for all k ≥ 217·868². Always count x k ≤ k^(2k). No number a
serves for all x < C. -/
def CountGrowth : Prop := (∀ x : O, (∃ a : ℕ, ∀ k, count x k ≤ a^k) ↔ x < C) ∧ (∀ x : O, C ≤ x → ∀ k ≥ 217*868^2, k^k ≤ (count x k)^2604) ∧
  (∀ (x : O) k, count x k ≤ k^(2*k)) ∧ ∀ a : ℕ, ∃ x < C, ∃ k, a^k < count x k
/-- **Bounds and first values** below ε₀, below ε_(ω^ω), below the first fixed point of a ↦ ε_a, and below ω^ω. -/
def CountSmall : Prop :=
  (∀ k ≥ 6, 2^k ≤ (count ε₀ k)^12) ∧ (∀ n, count ε₀ (n+2) ≤ 2*5^n) ∧ (∀ n, count (ε_ (ω^(ω:O))) (n+2) ≤ 2*6^n) ∧
  (∃ z : O, IsLeast {a | ε_ a = a} z ∧ ∀ k, count z k ≤ 10^(2*k)) ∧
  (∀ n, count (ω^(ω:O)) (n+2) = Fintype.card (Nat.Partition n)) ∧
  (List.range 15).map (fun n => count ε₀ (n+2)) = [1,1,2,4,9,19,42,90,196,421,908,1942,4159,8859,18855] ∧
  (List.range 15).map (fun n => count (ε_ (ω^(ω:O))) (n+2)) = [1,1,2,4,10,23,56,134,326,785,1901,4579,11045,26563,63862]

/-! ## 4. Several tapes with one counter -/

/-- **`Play l k n`**: from the tapes l and the counter k one can end with the counter n. At each step one chooses a tape that has more than two rows and makes one step on it, as in `PlainRun.Run` with
t = d = 0: only rule 3 raises the counter. -/
inductive Play : List Tape → ℕ → ℕ → Prop
  | done {l : List Tape} {k : ℕ} : (∀ P ∈ l, rule P = 1) → Play l k k
  | quiet {l l' : List Tape} {P Q : Tape} {k n : ℕ} : rule P = 2 ∨ rule P = 5 → call P 0 = some Q → Play (l ++ Q :: l') k n → Play (l ++ P :: l') k n
  | down {l l' : List Tape} {P Q : Tape} {k n : ℕ} : rule P = 3 → call P 0 = some Q → Play (l ++ Q :: l') (k+1) n → Play (l ++ P :: l') k n
  | limit {l l' : List Tape} {P Q : Tape} {k n : ℕ} : rule P = 4 → call P k = some Q → Play (l ++ Q :: l') k n → Play (l ++ P :: l') k n
/-- `z` is the natural sum of the ranks of the tapes. -/
inductive TapeSum : List Tape → O → Prop
  | nil : TapeSum [] 0
  | cons {P : Tape} {l : List Tape} {x y z : O} : PlainRank P x → TapeSum l y → NatSum x y z → TapeSum (P :: l) z
/-- **The greatest end is h_s(k)**, s the natural sum of the ranks, for finitely many tapes reached from the chain. Such an s exists and is below H. -/
def PlayGreatest : Prop := ∀ l : List Tape, (∀ P ∈ l, InChain P) → (∃ s < H, TapeSum l s) ∧
  ∀ (s : O) (k m : ℕ), TapeSum l s → Hardy s k m → IsGreatest {n | Play l k n} m

/-! ## Together -/

def CountResults : Prop := (PartsKnown ∧ NatSumKnown ∧ LeftKnown) ∧ (RowsFirst ∧ RowsSum ∧ RowsTop ∧ RowsSeq) ∧ (CountGrowth ∧ CountSmall) ∧ PlayGreatest

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainCount
