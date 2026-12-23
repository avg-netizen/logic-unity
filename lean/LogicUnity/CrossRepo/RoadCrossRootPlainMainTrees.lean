import LogicUnity.CrossRepo.RoadCrossRootPlainWritten
import LogicUnity.CrossRepo.RoadCrossRootPlainClasses

/-! # The trees of section 2 of the exposition (appendix B) and the wider trees of `OrdW`, as definitions

Definitions only. The parts follow the text of the exposition, except in two places, where the text is less exact than the library and the library is followed: the cuts
that `mk` can use (`Word.cutData`), and the conditions on the ranks in the wider trees (`WTree.Rank`).
They use mathlib and definitions of the files `RoadCrossRootPlain`, `…PlainNames`, `…PlainOps`, `…PlainBlocks`, `…PlainTrees`, `…PlainRead`,
`…PlainClasses`, all in the namespace `Plain`. (These files import the library, because they also contain the proofs of agreement; none of the definitions used here does.)
That `RecBlock` and `WideBlock` are the blocks of the library is proved in `RoadCrossRootPlainMainTreesFrom` and `RoadCrossRootPlainMainWideProof`.

An ordinal in place of a term: where the exposition speaks of descriptions and expressions, only their values are used here. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open scoped Ordinal
open Ordinal

private abbrev O := Ordinal.{0}

/-! ## The constant C and the functions F_n[p,q] (B.1) -/

/-- **C** is the rank of the tape with the 8 rows `eight`. (The supremum of a set with one element.) -/
noncomputable def C : O := sSup {x | PlainRank eight x}

/-- **The function G[p,q]**: G[p,0] = G, and for q > 0 it enumerates the common fixed points of all functions G[p,b] and z ↦ (G[p,b])[r,z](0), b < q, r < p. -/
noncomputable def veb (G : O → O) (p q : O) : O → O :=
  if q = 0 then G else enumOrd {x | ∀ b, ∀ _ : b < q, veb G p b x = x ∧ ∀ r, ∀ _ : r < p, veb (veb G p b) r x 0 = x}
termination_by (p,q)

/-- **The functions F_n**: F_0(a) = ε_a, and F_(n+1) enumerates the fixed points z of F_n such that F_n[r,z](0) = z for every r < z. -/
noncomputable def fam : ℕ → O → O
  | 0 => fun a => ε_ a
  | n+1 => enumOrd {z | fam n z = z ∧ ∀ r < z, veb (fam n) r z 0 = z}

/-- z is the value number c, counted from 0, of the function G above x. -/
def Nth (G : O → O) (x c z : O) : Prop := ∃ o, IsLeast {o | x < G o} o ∧ z = G (o+c)

mutual
/-- **The values of expressions** in which every number is at least n: C, and the c-th value of F_i[p,q] above p, with i ≥ n, and p, q and c formed with numbers ≥ i. -/
inductive Value : ℕ → O → Prop
  | start (n : ℕ) : Value n C
  | step {n i : ℕ} {p q c z : O} : n ≤ i → Value i p → Value i q → Sum i c → Nth (veb (fam i) p q) p c z → Value n z
/-- The finite sums of powers of ω, the exponents of the form f with 0 < f < ε₀, or v + f with a value v and f < ε₀. -/
inductive Sum : ℕ → O → Prop
  | zero (n : ℕ) : Sum n 0
  | low {n : ℕ} {f c : O} : 0 < f → f < ε₀ → Sum n c → Sum n (ω^f + c)
  | high {n : ℕ} {v f c : O} : Value n v → f < ε₀ → Sum n c → Sum n (ω^(v+f) + c)
end

/-! ## Trees, jumps and words: how they are written (B.2 to B.4) -/

/-- What stands after the word of a composite: nothing, a row that points to the start j of the word, or this row and one more, which points to it. -/
inductive Ending
  | none | one | two
/-- The closing rows at the row number k, for a word that starts at j. -/
def Ending.rows : Ending → ℕ → ℕ → Tape
  | .none, _, _ => []
  | .one, j, k => [link j k]
  | .two, j, k => [link j k,link k (k+1)]

/-- One step on the way from a word to a cut in it: into the first or second word of a `cat`, under the closing row of a `cap`, or (as the last step) to the cut
that an `mk` has used already. -/
inductive Dir'
  | left | right | under | again

mutual
/-- **Trees.** `over e B X s w` is the variant of the composite `comp e B s w` in which the tree X, which occurs in w, takes the place of the base in the computation. -/
inductive Tree
  | leaf (U : Tape)
  | stub (B : Tree)
  | comp (e : Ending) (B : Tree) (s : Jump) (w : Word)
  | over (e : Ending) (B X : Tree) (s : Jump) (w : Word)
/-- **Jumps**: the ε-jump, and the jump with number n, position P and coefficient Q. -/
inductive Jump
  | eps
  | ins (n : ℕ) (P Q : Tree)
/-- **Words**, in the order of the table in B.4. The jump s in `cap`, … is the jump that the word carries. -/
inductive Word
  | one (s : Jump)
  | put (s : Jump) (X : Tree)
  | sm (s : Jump) (X : Tape)
  | cat (a b : Word)
  | cap (s : Jump) (a : Word)
  | ovr (s : Jump) (a : Word) (X : Tape)
  | hi (s : Jump) (a : Word) (N : ℕ)
  | mk (s : Jump) (a : Word) (cut : List Dir') (v : ℕ)
  | inn (s : Jump) (a : Word)
  | ptr (s : Jump) (a b : Word)
  | nst (s : Jump) (a b c : Word)
end

mutual
/-- The rows of a tree. -/
def Tree.rows : Tree → Tape
  | .leaf U => U
  | .stub B => let j := next B.rows; B.rows ++ [([3,4,j,j+1],1),link j (j+1),link (j+1) (j+2)]
  | .comp e B _ w => let j := next B.rows; B.rows ++ w.rows j ++ e.rows j (j + (w.rows j).length)
  | .over e B _ _ w => let j := next B.rows; B.rows ++ w.rows j ++ e.rows j (j + (w.rows j).length)
/-- The rows of a jump at the row number j. -/
def Jump.rows : Jump → ℕ → Tape
  | .eps, j => epsJump j
  | .ins n P Q, j => jump n P.rows Q.rows j
/-- The rows of a word that starts at the row number j. -/
def Word.rows : Word → ℕ → Tape
  | .one s, j => s.rows j
  | .put s X, j => s.rows j ++ place j (j + (s.rows j).length) X.rows
  | .sm s X, j => s.rows j ++ place j (j + (s.rows j).length) X
  | .cat a b, j => a.rows j ++ b.rows (j + (a.rows j).length)
  | .cap _ a, j => a.rows j ++ [link j (j + (a.rows j).length)]
  | .ovr _ a X, j => a.rows j ++ place j (j + (a.rows j).length) X
  -- the rows point to the starts of the parts N+2, …, 1, and the last one to that of part N+3
  | .hi _ a N, j => let l := (a.starts (N+3) j).reverse; a.rows j ++ pointTo (l.tail ++ l.take 1) (j + (a.rows j).length)
  | .mk _ a p v, j => a.rows j ++ links (a.cut p j) (j + (a.rows j).length) (v+1)
  | .inn _ a, j => let k := j + (a.rows j).length; a.rows j ++ [link j k,link k (k+1)]
  | .ptr _ a b, j =>
    let m := j + (a.rows j).length
    let k := m + (b.rows m).length
    a.rows j ++ b.rows m ++ [link j k,link m (k+1)]
  | .nst _ a b c, j =>
    let m := j + (a.rows j).length
    let l := m + (b.rows m).length
    let k := l + (c.rows l).length
    a.rows j ++ b.rows m ++ c.rows l ++ [link m k,link j (k+1),link l (k+2)]
/-- The row numbers at which the first m parts of a word a₁ (a₂ (a₃ …)) begin. -/
def Word.starts : Word → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | .cat a b, m+1, j => j :: b.starts m (j + (a.rows j).length)
  | _, _+1, j => [j]
/-- The row number of a cut: a cut is the start of the second word of a `cat`. -/
def Word.cut : Word → List Dir' → ℕ → ℕ
  | .cat a _, [], j => j + (a.rows j).length
  | .cat a _, .left::p, j => a.cut p j
  | .cat a b, .right::p, j => b.cut p (j + (a.rows j).length)
  | .cap _ a, .under::p, j => a.cut p j
  | .mk _ a p _, .again::_, j => a.cut p j
  | _, _, j => j
end

/-- The number of parts of a word a₁ (a₂ (a₃ …)). -/
def Word.parts : Word → ℕ
  | .cat _ b => b.parts + 1
  | _ => 1

/-- For the way to a cut that no `mk` has used: how many different starts, apart from the start of the whole word, have a closing row over the cut. `b`: the start of the
present word is that of the whole word, or has been counted. -/
def Word.newStarts : Word → List Dir' → Bool → Option ℕ
  | .cat _ _, [], _ => some 0
  | .cat a _, .left::p, b => a.newStarts p b
  | .cat _ c, .right::p, _ => c.newStarts p false
  | .cap _ a, .under::p, b => (a.newStarts p true).map fun m => if b then m else m+1
  | _, _, _ => none

/-- **The data (m, r) of a cut** that can be used in `mk`. The cut lies under at least one closing row; the outermost one points to the start of the word; m+1 is the
number of different starts to which these closing rows point; r is the number of rows that earlier `mk`s have added for this cut. (A cut that an `mk` has
used can be used again after this `mk`, also when a word to the right or a closing row has been added; not if the word of the `mk` stands to the right in a `cat`.) -/
def Word.cutData : Word → List Dir' → Option (ℕ × ℕ)
  | .cat a _, .left::p => a.cutData p
  | .cap _ a, .under::p => match a.newStarts p true with
    | some m => some (m,0)
    | none => a.cutData p
  | .mk _ a p v, [.again] => (a.cutData p).map fun t => (t.1,t.2+v+1)
  | _, _ => none

/-! ## Amounts and ranks (B.4 and B.6) -/

/-- What of a jump matters: nothing for the ε-jump; the number n and the ranks p, q of position and coefficient for the others. -/
abbrev JumpData := Option (ℕ × O × O)

/-- **The function of a jump**: a ↦ ε_a, or F_n[p,q]. -/
noncomputable def JumpData.fn : JumpData → O → O
  | none => fun a => ε_ a
  | some (n,p,q) => veb (fam n) p q

/-- **The order of the jumps**: first the ε-jump, then the others by (n,p,q), in the lexicographic order. -/
def JumpData.Before : JumpData → JumpData → Prop
  | none, some _ => True
  | some (n',p',q'), some (n,p,q) => n' < n ∨ n' = n ∧ (p' < p ∨ p' = p ∧ q' < q)
  | _, none => False

/-- **A part of a word that carries the jump t and has the amount c for it counts d for the jump s**, over a block of rank z: d = c if t = s; otherwise d = 0, if t
comes before s = (n,p,q), the ranks p', q' of t are "under" p, q, and so are all epsilon numbers up to c. (`Under z p q v`: v ≤ z or v < p or v < q. If the first
exponent of c is v + f as in B.4, then v is the greatest epsilon number up to c.) -/
def Counts (z : O) (s t : JumpData) (c d : O) : Prop :=
  t = s ∧ d = c ∨
  d = 0 ∧ t.Before s ∧ ∀ n p q, s = some (n,p,q) → (∀ n' p' q', t = some (n',p',q') → Under z p q p' ∧ Under z p q q') ∧ ∀ v, ω^v = v → v ≤ c → Under z p q v

/-- E_0(u) = u, E_(m+1)(u) = ω^(E_m(u)). -/
noncomputable def tow (u : O) : ℕ → O
  | 0 => u
  | m+1 => ω^tow u m

/-- What a composite adds to the index if its word has the amount c. -/
noncomputable def Ending.added : Ending → O → O
  | .none, c => c
  | .one, c => c*ω
  | .two, c => c*ω^(ω:O)

/-- **The rank of a composite** with the amount c for the jump s, over a block of rank x: G(o + c), G(o + c·ω) or G(o + c·ω^ω), with G the function of s and o least with
G(o) > x. If s has a number n, the ranks p, q and the added sum are formed with numbers ≥ n. -/
def Closes (e : Ending) (s : JumpData) (x c z : O) : Prop :=
  c ≠ 0 ∧ (e = .none → ¬ ∃ d, c = d+1) ∧ (∀ n p q, s = some (n,p,q) → Value n p ∧ Value n q ∧ Sum n (e.added c)) ∧ Nth s.fn x (e.added c) z

/-- **Leaves**: assembled blocks whose rank is an epsilon number, written blocks of level 0, computed blocks. -/
def Leaf (U : Tape) : Prop := (∃ x, Assembled U x ∧ ω^x = x) ∨ Written 0 U ∨ ∃ n h r, Computed n h r U

/-- The word contains the block X as the letter of a `put`, or as position or coefficient of the jump of a `one`, `put` or `sm`. -/
def Jump.Has (X : Tape) : Jump → Prop
  | .eps => False
  | .ins _ P Q => P.rows = X ∨ Q.rows = X
def Word.Has (X : Tape) : Word → Prop
  | .one s | .sm s _ => s.Has X
  | .put s Y => s.Has X ∨ Y.rows = X
  | .cat a b | .ptr _ a b => a.Has X ∨ b.Has X
  | .cap _ a | .ovr _ a _ | .hi _ a _ | .mk _ a _ _ | .inn _ a => a.Has X
  | .nst _ a b c => a.Has X ∨ b.Has X ∨ c.Has X
/-- The word is not `one`, `put`, `sm` or `cat`. -/
def Word.Shut : Word → Prop
  | .one _ | .put _ _ | .sm _ _ | .cat _ _ => False
  | _ => True

mutual
/-- **`t.Rank z`**: the tree t has a description, and its rank is z. -/
def Tree.Rank : Tree → O → Prop
  | .leaf U, z => Leaf U ∧ PlainRank (stem ++ U) z
  | .stub B, z => ∃ a, B.Rank (ε_ a) ∧ z = ε_ (a+ω^(ω:O))
  | .comp e B s w, z => ∃ x t c, B.Rank x ∧ s.Is t ∧ w.Amt x t c ∧ (e = .none → w.Last t) ∧ Closes e t x c z
  | .over e B X s w, z => ∃ b x t c, B.Rank b ∧ X.Rank x ∧ Value 0 x ∧ b ≤ x ∧ w.Has X.rows ∧ s.Is t ∧ w.Amt x t c ∧
      (e = .none → w.Shut ∧ w.Last t) ∧ Closes e t x c z
/-- The data of a jump; the ranks of position and coefficient have to be values of expressions. -/
def Jump.Is : Jump → JumpData → Prop
  | .eps, t => t = none
  | .ins n P Q, t => ∃ p q, P.Rank p ∧ Value 0 p ∧ Q.Rank q ∧ Value 0 q ∧ t = some (n,p,q)
/-- **`w.Amt z t c`**: over a block of rank z the word w has the amount c for the jump t. -/
def Word.Amt : Word → O → JumpData → O → Prop
  | .one s, z, t, c => ∃ u, s.Is u ∧ Counts z t u 1 c
  | .put s X, z, t, c => ∃ u r, s.Is u ∧ X.Rank r ∧ Value 0 r ∧ Counts z t u r c
  | .sm s X, z, t, c => ∃ u r, s.Is u ∧ Assembled X r ∧ r < ε₀ ∧ Counts z t u r c
  | .cat a b, z, t, c => ∃ x y, a.Amt z t x ∧ b.Amt z t y ∧ c = x+y
  | .cap s a, z, t, c => ∃ u x, s.Is u ∧ a.Amt z u x ∧ x ≠ 0 ∧ Counts z t u (x*ω) c
  | .ovr s a X, z, t, c => ∃ u x r, s.Is u ∧ a.Amt z u x ∧ x ≠ 0 ∧ Assembled X r ∧ r < ε₀ ∧ r ≠ 1 ∧ Counts z t u (x*r) c
  | .hi s a N, z, t, c => ∃ u x, s.Is u ∧ a.Amt z u x ∧ x ≠ 0 ∧ N+3 ≤ a.parts ∧ Counts z t u (x*ω^tow (ω^(ω:O)) N) c
  | .mk s a p v, z, t, c => ∃ u x m r, s.Is u ∧ a.Amt z u x ∧ x ≠ 0 ∧ a.cutData p = some (m,r) ∧ Counts z t u (x*ω^tow (ω^((r+v+1 : ℕ):O)) m) c
  | .inn s a, z, t, c => ∃ u x, s.Is u ∧ a.Amt z u x ∧ x ≠ 0 ∧ Counts z t u (x*ω^(ω:O)) c
  | .ptr s a b, z, t, c => ∃ u x y, s.Is u ∧ a.Amt z u x ∧ b.Amt z u y ∧ x+y ≠ 0 ∧ Counts z t u ((x+y)*ω^(ω:O)) c
  | .nst s a b d, z, t, c => ∃ u x y v, s.Is u ∧ a.Amt z u x ∧ b.Amt z u y ∧ d.Amt z u v ∧ x+y+v ≠ 0 ∧ Counts z t u ((x+y+v)*ω^((ω:O)^(ω:O))) c
/-- The last part of the word carries the jump t. -/
def Word.Last : Word → JumpData → Prop
  | .cat _ b, t => b.Last t
  | .one s, t | .put s _, t | .sm s _, t | .cap s _, t | .ovr s _ _, t | .hi s _ _, t | .mk s _ _ _, t | .inn s _, t | .ptr s _ _, t | .nst s _ _ _, t => s.Is t
end

/-- **The blocks of the recursive class**: the rows of the trees with a description. -/
def RecBlock (U : Tape) : Prop := ∃ (t : Tree) (z : O), t.Rank z ∧ t.rows = U

/-! ## The wider trees of `OrdW` (appendix D)

Here the parts of a tree can be blocks with other ranks than epsilon numbers. A word is written like a word of the trees above, but its closing rows carry no jump of
their own: the jump of a closing row is the largest one in the word. -/

mutual
/-- **Wider trees.** -/
inductive WTree
  | leaf (U : Tape)
  | mul (A B : WTree)
  | pow (A B : WTree)
  | self (A : WTree)
  | stub (B : WTree)
  | comp (B : WTree) (w : WWord)
  | over (B X : WTree) (w : WWord)
/-- Their jumps. -/
inductive WJump
  | eps
  | ins (n : ℕ) (P Q : WTree)
/-- Their words. -/
inductive WWord
  | one (s : WJump)
  | cat (a b : WWord)
  | cap (a : WWord)
  | ovr (a : WWord) (X : WTree)
  | mk (a : WWord) (cut : List Dir') (v : ℕ)
end

mutual
/-- The rows of a wider tree: those of x·y, x^y and x^x are placed as in the closure `Composed`, the others as in the trees above, with closing rows only inside the word. -/
def WTree.rows : WTree → Tape
  | .leaf U => U
  | .mul A B => A.rows ++ place 3 (next A.rows) B.rows
  | .pow A B => A.rows ++ place 4 (next A.rows) B.rows
  | .self A => A.rows ++ [([3,4,next A.rows,next A.rows+1],1)]
  | .stub B => (Tree.stub (.leaf B.rows)).rows
  | .comp B w | .over B _ w => B.rows ++ w.word.rows (next B.rows)
/-- The jump with the rows of its two parts as leaves. -/
def WJump.jump : WJump → Jump
  | .eps => .eps
  | .ins n P Q => .ins n (.leaf P.rows) (.leaf Q.rows)
/-- The word as a word above; only its rows and its cuts are used, so any jump can stand at the closing rows. -/
def WWord.word : WWord → Word
  | .one s => .one s.jump
  | .cat a b => .cat a.word b.word
  | .cap a => .cap .eps a.word
  | .ovr a X => .ovr .eps a.word X.rows
  | .mk a p v => .mk .eps a.word p v
end

/-- X is the block, or a factor, base or exponent in it. -/
def WTree.Has (X : Tape) : WTree → Prop
  | .mul A B => (WTree.mul A B).rows = X ∨ A.Has X ∨ B.Has X
  | .pow A B => (WTree.pow A B).rows = X ∨ A.Has X ∨ B.Has X
  | .self A => (WTree.self A).rows = X ∨ A.Has X
  | B => B.rows = X
/-- X is position or coefficient of a jump of the word, or is contained in a block placed in it. -/
def WWord.Has (X : Tape) : WWord → Prop
  | .one .eps => False
  | .one (.ins _ P Q) => P.rows = X ∨ Q.rows = X
  | .cat a b => a.Has X ∨ b.Has X
  | .cap a | .mk a _ _ => a.Has X
  | .ovr a Y => a.Has X ∨ Y.Has X

/-- s is the larger one of the jumps t and u. -/
def Larger (t u s : JumpData) : Prop := t.Before u ∧ s = u ∨ ¬ t.Before u ∧ s = t

mutual
/-- **`B.Rank z`**: the wider tree B has a rank, and it is z. In `stub`, `comp` and `over` the rank of the base is an epsilon number, and in `comp` and `over` the word
has at least the amount ω for its largest jump, which its last part carries. In `over` the word ends with a closing row over the tree X, which is computed in place of the base. -/
def WTree.Rank : WTree → O → Prop
  | .leaf U, z => Composed (BlocksZ RecBlock) U ∧ PlainRank (stem ++ U) z
  | .mul A B, z => ∃ x y, A.Rank x ∧ B.Rank y ∧ z = x*y
  | .pow A B, z => ∃ x y, A.Rank x ∧ B.Rank y ∧ x ≠ 1 ∧ z = x^y
  | .self A, z => ∃ x, A.Rank x ∧ x ≠ 1 ∧ z = x^x
  | .stub B, z => ∃ a, B.Rank (ε_ a) ∧ z = ε_ (a+ω^(ω:O))
  | .comp B w, z => ∃ x s c, B.Rank x ∧ ω^x = x ∧ w.Top s ∧ w.Last s ∧ w.Amt x s c ∧ ω ≤ c ∧ Nth s.fn x c z
  | .over B X w, z => ∃ b x s c, B.Rank b ∧ ω^b = b ∧ X.Rank x ∧ ω^x = x ∧ b ≤ x ∧ w.Shows X.rows ∧ w.Top s ∧ w.Last s ∧ w.Amt x s c ∧ ω ≤ c ∧ Nth s.fn x c z
/-- The data of a jump; the ranks of position and coefficient have to be epsilon numbers from C on. -/
def WJump.Is : WJump → JumpData → Prop
  | .eps, t => t = none
  | .ins n P Q, t => ∃ p q, P.Rank p ∧ ω^p = p ∧ C ≤ p ∧ Q.Rank q ∧ ω^q = q ∧ C ≤ q ∧ t = some (n,p,q)
/-- s is the largest jump of the word. -/
def WWord.Top : WWord → JumpData → Prop
  | .one t, s => t.Is s
  | .cat a b, s => ∃ t u, a.Top t ∧ b.Top u ∧ Larger t u s
  | .cap a, s | .ovr a _, s | .mk a _ _, s => a.Top s
/-- The last part of the word carries the jump s. -/
def WWord.Last : WWord → JumpData → Prop
  | .one t, s => t.Is s
  | .cat _ b, s => b.Last s
  | .cap a, s | .ovr a _, s | .mk a _ _, s => a.Top s
/-- **`w.Amt z s c`**: over a block of rank z the word w has the amount c for the jump s. The rank r of a placed block is not 1, and it is below ε₀ or at least C. -/
def WWord.Amt : WWord → O → JumpData → O → Prop
  | .one t, z, s, c => ∃ u, t.Is u ∧ Counts z s u 1 c
  | .cat a b, z, s, c => ∃ x y, a.Amt z s x ∧ b.Amt z s y ∧ c = x+y
  | .cap a, z, s, c => ∃ u x, a.Top u ∧ a.Amt z u x ∧ x ≠ 0 ∧ Counts z s u (x*ω) c
  | .ovr a X, z, s, c => ∃ u x r, a.Top u ∧ a.Amt z u x ∧ x ≠ 0 ∧ X.Rank r ∧ r ≠ 1 ∧ (r < ε₀ ∨ C ≤ r) ∧ Counts z s u (x*r) c
  | .mk a p v, z, s, c => ∃ u x m r, a.Top u ∧ a.Amt z u x ∧ x ≠ 0 ∧ a.word.cutData p = some (m,r) ∧ Counts z s u (x*ω^tow (ω^((r+v+1 : ℕ):O)) m) c
/-- The word ends with a closing row over X. A block that is itself placed by this row counts only if its rank is no epsilon number. -/
def WWord.Shows (X : Tape) : WWord → Prop
  | .cap a | .mk a _ _ => a.Has X
  | .ovr a Y => a.Has X ∨ Y.Has X ∧ ∀ r, Y.Rank r → ω^r ≠ r
  | _ => False
end

/-- **The wider blocks**: the rows of the wider trees with a rank. -/
def WideBlock (U : Tape) : Prop := ∃ (B : WTree) (z : O), B.Rank z ∧ B.rows = U

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
