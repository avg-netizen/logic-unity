import LogicUnity.CrossRepo.RoadCrossRootWqoFine
import LogicUnity.CrossRepo.RoadCrossRootPureRed
import LogicUnity.CrossRepo.RoadCrossRootPureNot
import LogicUnity.CrossRepo.RoadCrossRootLeafRun
/-!
# CROSS-ROOT: the amount of a canonical word, without markers

`Co.am` computes an amount from a form `Co`, the base and the step. The marker of a closing is not searched: it is the
largest step of the closed word (`Co.top`). `K` gives the keys of the steps, `Λ` the digit of a placed letter.
The proofs are in the next modules.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {U V X Y Z T : Pat} {D E : Desc} {i j n m x : ℕ} {c d : Cnf} {u v w : Expr} {k k' : SKey} {f h : NONote}

/-! ## Closings -/

/-- `n` rows to the start of the word. -/
def capsP (n : ℕ) : Pat := (List.range n).map fun i => nodeRow 3 (4+i)

theorem capsP_len (n : ℕ) : (capsP n).length = n := by simp [capsP]

theorem capsP_one : capsP 1 = c34 := rfl

theorem capsP_succ (n : ℕ) : capsP (n+1) = capsP n ++ [nodeRow 3 (4+n)] := by
  simp [capsP,List.range_succ]

theorem capsP_mul (n : ℕ) : product (capsP n) c34 = capsP (n+1) := by
  rw [capsP_succ,Product.product,capsP_len]
  congr 1
  simp [c34,liftAt,mapRow,nodeRow,sh]
  omega

theorem capsP_add (n : ℕ) : ∀ m, product (capsP n) (capsP m) = capsP (n+m)
  | 0 => product_nil_right _
  | m+1 => by rw [← capsP_mul m,← Co.product_assoc,capsP_add n m,capsP_mul]; rfl

/-- The two tests that a level of the program uses: `sm` for small blocks (compare `smallG`), `tp` for tapes (compare `Tr.desc`). -/
structure Rdr where
  sm : Pat → Option NONote
  tp : Pat → Option Desc

/-- Products of blocks that are read as small. -/
inductive Sml : Pat → NONote → Prop
  | one {n : ℕ} {X : Pat} {f : NONote} (h : smallG n X = some f) (ne : f ≠ 0) : Sml X f
  | mul {n : ℕ} {X Y : Pat} {f g : NONote} (h : smallG n X = some f) (ne : f ≠ 0) (t : Sml Y g) : Sml (product X Y) (f+g)

section
variable (S : Pat → Option NONote)

/-- The block of a small rank, not zero, by the test `S`. -/
def nzS (X : Pat) : Option NONote := (S X).bind fun f => if f = 0 then none else some f

def sxF : ℕ → Pat → Option NONote
  | 0, _ => none
  | n+1, X => (nzS S X).orElse fun _ => (List.range X.length).findSome? fun i => if BCut X i then
      (nzS S (X.take i)).bind fun f => (sxF n (unlift i (X.drop i))).map fun g => f+g else none

/-- The exponent of a product of small blocks. -/
def sx (X : Pat) : Option NONote := sxF S (X.length+1) X

/-- The sum of a word after the rows `X` to its start. -/
def clM (X : Pat) (c : Cnf) : Option Cnf :=
  if c.isEmpty = true ∨ X = [] then none else
  if X = capsP X.length then some ((fun c => cnfMulPow c nOne)^[X.length] c) else (sx S X).map (cnfMulPow c)
end

/-! ## The largest step -/

/-- The larger one of two keys. -/
def maxK (a b : SKey) : SKey := if skeyLt a b = true then b else a

/-- The readings of the placed blocks: `dig` for a step with a block, `cls` for a word that is closed by a block. -/
structure Lam where
  dig : Pat → Option Cnf
  cls : Pat → Cnf → Option Cnf

namespace Co

def asSt : Co → Option Pat
  | .st T => some T
  | _ => none

def isCat : Co → Bool
  | .cat _ _ => true
  | _ => false

section
variable (K : ℕ → Pat → Option SKey) (Λ : Lam)

/-- The largest step of a word. -/
def top : Co → ℕ → Option SKey
  | .st T, j => K j T
  | .cat a b, j => (a.top j).bind fun x => (b.top (j+(a.den j).length)).map (maxK x)
  | .ov a _, j => a.top j
  | .mk a _ _, j => a.top j

/-- The largest step of the last piece. -/
def lastK : Co → ℕ → Option SKey
  | .cat a b, j => b.lastK (j+(a.den j).length)
  | .st T, j => top K (.st T) j
  | .ov a _, j => top K a j
  | .mk a _ _, j => top K a j

/-- The number of new starts closed on the way to the slot `x`; compare `Wd.dep`. -/
def dpC : Bool → Co → ℕ → ℕ → Option ℕ
  | o, .cat a b, j, x => if x < j+(a.den j).length then dpC o a j x else
      if x = j+(a.den j).length then some 0 else dpC false b (j+(a.den j).length) x
  | o, .ov a X, j, x => if X = capsP X.length then (dpC true a j x).map fun d => if o = true then d else d+1 else none
  | _, _, _, _ => none

mutual
/-- **The amount of a word in the step `k` over the base `D`.** -/
def am (D : Desc) : Co → ℕ → SKey → Option Cnf
  | .st T, j, k => (K j T).bind fun m => absorbS D k m [(none,0)]
  | .cat a b, j, k => (am D a j k).bind fun c => (am D b (j+(a.den j).length) k).map fun d => cnfAdd c d
  | .ov a X, j, k => match a.asSt with
      | some T => (K j T).bind fun m => (Λ.dig X).bind fun c => absorbS D k m c
      | none => (top K a j).bind fun m => (am D a j m).bind fun c => (Λ.cls X c).bind fun d => absorbS D k m d
  | .mk a x v, j, k => (top K a j).bind fun m =>
      (((ds D a j x).bind fun t => (am D a j m).bind fun c => if c.isEmpty = true then none else
          some (cnfMulPow c (rpN t.1 (t.2+v)))).orElse fun _ =>
        if v = 0 ∧ a.isCat = false then (fl D a j x m).bind fun t => match t.2 with
          | 0 => none
          | n+1 => if t.1.isEmpty = true then none else some (cnfMulPow t.1 (rpN n 0))
        else none).bind fun d => absorbS D k m d
/-- The depth of the cut `x` and the number of rows to it; compare `Wd.dS`. -/
def ds (D : Desc) : Co → ℕ → ℕ → Option (ℕ × ℕ)
  | .cat a b, j, x => if x < j+(a.den j).length then ds D a j x else none
  | .ov a X, j, x => if X = capsP X.length then match dpC true a j x with
      | some d => some (d,0)
      | none => ds D a j x
      else none
  | .mk a y v, j, x => if x = y then (top K a j).bind fun m => (am D a j m).bind fun c =>
      if c.isEmpty = true then none else (ds D a j x).map fun t => (t.1,t.2+v+1) else none
  | .st _, _, _ => none
/-- Nested closings of the last pieces, up to the cut `x`: the sum of all pieces, and the number of closings. -/
def fl (D : Desc) : Co → ℕ → ℕ → SKey → Option (Cnf × ℕ)
  | .cat a b, j, x, k => (am D a j k).bind fun c => if x = j+(a.den j).length then
      (am D b (j+(a.den j).length) k).map fun d => (cnfAdd c d,0) else
      (fl D b (j+(a.den j).length) x k).map fun t => (cnfAdd c t.1,t.2)
  | .ov a X, j, x, k => if X = capsP 1 ∧ a.isCat = true then (fl D a j x k).map fun t => (t.1,t.2+1) else none
  | _, _, _, _ => none
end

/-- The word ends with a closed row. -/
def shC : Co → ℕ → Bool
  | .st _, _ => false
  | .cat _ _, _ => false
  | .ov a X, _ => match a.asSt with
      | some _ => match Λ.dig X with
        | some ((_,e)::_) => decide (e ≠ 0)
        | _ => false
      | none => true
  | .mk _ _ _, _ => true

/-- The parts of a key. -/
def kx : Option SKey → List Expr
  | some (some k) => [k.2.1,k.2.2]
  | _ => []
/-- The expression of the first digit. -/
def dx : Option Cnf → List Expr
  | some ((some w,_)::_) => [w]
  | _ => []

/-- The parts and letters of a word. -/
def prt : Co → ℕ → List Expr
  | .st T, j => kx (K j T)
  | .cat a b, j => a.prt j ++ b.prt (j+(a.den j).length)
  | .ov a X, j => a.prt j ++ if a.asSt = none then [] else dx (Λ.dig X)
  | .mk a _ _, j => a.prt j
end

end Co

/-! ## Keys and letters from a reader of tapes -/

/-- Every answer of the two tests is right. -/
def SndR (g : Rdr) : Prop := (∀ X f, g.sm X = some f → ∃ n, smallG n X = some f) ∧
  ∀ U D, g.tp U = some D → ∃ s : Tr, s.rows = U ∧ s.desc = some D
/-- The two tests are exact: `sm` finds the small blocks, `tp` the described trees. -/
def ExaR (g : Rdr) : Prop := (∀ X f, g.sm X = some f ↔ ∃ n, smallG n X = some f) ∧
  ∀ U D, g.tp U = some D ↔ ∃ s : Tr, s.rows = U ∧ s.desc = some D
theorem ExaR.snd {g : Rdr} (h : ExaR g) : SndR g := ⟨fun X f => (h.1 X f).mp,fun U D => (h.2 U D).mp⟩

/-- The key of a step at the slot `j`. -/
def keyG (g : Rdr) (j : ℕ) (T : Pat) : Option SKey := (stepOf j T).bind fun s => match s with
  | none => some none
  | some (i,P,Q) => ((g.tp P).bind asExpr).bind fun u => ((g.tp Q).bind asExpr).map fun v => some (i,u,v)

/-- The digit of a step with the block `X`: small blocks, or a letter and then small blocks. -/
def digG (g : Rdr) (X : Pat) : Option Cnf :=
  (clM g.sm X [(none,0)]).orElse fun _ => (List.range (X.length+1)).findSome? fun i =>
    ((g.tp (X.take i)).bind asExpr).bind fun w => if i = X.length then some [(some w,0)] else
      if BCut X i then clM g.sm (unlift i (X.drop i)) [(some w,0)] else none

/-- The readings of placed blocks with the tests `g`. -/
def letG (g : Rdr) : Lam := ⟨digG g,clM g.sm⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
