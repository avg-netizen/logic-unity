import PureLow
import TreeEx

/-!
# CROSS-ROOT: marking the rows of a tape

`marks` reads a tape once from left to right. A row gets the mark `none` if it belongs to a step, and `some a`
if it belongs to a letter or a closing of the word that starts at the slot `a`. The state is the list of open starts and the
step that is being read. `Wd.tags` gives the marks from the syntax of a word.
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

/-- The first entry of a row that is not one of `0`, `1`, `2`. -/
def tgt (r : Row × ℕ) : Option ℕ := r.1.find? fun x => decide (3 ≤ x)

/-- Drop the open starts above `x`. -/
def popTo (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | a::l => if a ≤ x then a::l else popTo x l

/-- The open starts, last first, and the step that is being read: its start, and whether the last row had the entry `3`. -/
structure St where
  st : List ℕ
  md : Option (ℕ × Bool)
  deriving DecidableEq

/-- The row belongs to the step that is being read. -/
def inStep (md : Option (ℕ × Bool)) (pos : ℕ) (r : Row × ℕ) : Bool := match md with
  | none => false
  | some (a,b) => (r.1.all fun x => decide (x < 3) || decide (a < x)) ||
      (if b = true then decide (r = nodeRow a pos) else r.1.contains 3)

/-- One row. -/
def scanR (S : St) (pos : ℕ) (r : Row × ℕ) : Option ℕ × St :=
  if r = BOGainMultiplication.stub pos then (none,⟨pos::S.st,some (pos,true)⟩) else
  if inStep S.md pos r = true then (none,⟨S.st,S.md.map fun m => (m.1,r.1.contains 3)⟩) else
    let l := match tgt r with
      | none => S.st
      | some x => popTo x S.st
    (some (l.headD 0),⟨l,none⟩)

/-- The marks of the rows from the slot `pos` on, and the last state. -/
def marks : Pat → ℕ → St → List (Option ℕ) × St
  | [], _, S => ([],S)
  | r::U, pos, S =>
    let x := scanR S pos r
    let y := marks U (pos+1) x.2
    (x.1::y.1,y.2)

/-- The marks of a word without `ptr`, `nst`, `hi` at the slot `j`. -/
def Wd.tags : Wd → ℕ → List (Option ℕ)
  | .one s, j => List.replicate (s.step j).length none
  | .put s X, j => List.replicate (s.step j).length none ++ List.replicate X.rows.length (some j)
  | .sm s X _, j => List.replicate (s.step j).length none ++ List.replicate X.length (some j)
  | .cat a b, j => a.tags j ++ b.tags (j+(a.den j).length)
  | .cap _ a, j => a.tags j ++ [some j]
  | .inn _ a, j => a.tags j ++ [some j,some j]
  | .ovr _ a X _, j => a.tags j ++ List.replicate X.length (some j)
  | .mk _ w _ v, j => w.tags j ++ List.replicate (v+1) (some j)
  | _, _ => []
inductive Co
  | st (T : Pat)
  | cat (a b : Co)
  | ov (a : Co) (X : Pat)
  | mk (a : Co) (x v : ℕ)
  deriving DecidableEq, Repr
def Wd.core : Wd → ℕ → Co
  | .one s, j => .st (s.step j)
  | .put s X, j => if X.rows = [] then .st (s.step j) else .ov (.st (s.step j)) X.rows
  | .sm s X _, j => if X = [] then .st (s.step j) else .ov (.st (s.step j)) X
  | .cat a b, j => .cat (a.core j) (b.core (j+(a.den j).length))
  | .cap _ a, j => .ov (a.core j) [nodeRow 3 4]
  | .inn _ a, j => .ov (a.core j) [nodeRow 3 4,nodeRow 4 5]
  | .ovr _ a X _, j => .ov (a.core j) X
  | .mk _ w p v, j => .mk (w.core j) (w.mkpos p j) v
  | _, _ => .st []
def joinC : List Co → Co
  | [] => .st []
  | [a] => a
  | a::l => .cat a (joinC l)
def Co.can : Co → List Co
  | .st T => [.st T]
  | .cat a b => a.can ++ b.can
  | .ov a X => match a.can with
    | [.ov l Y] => [.ov l (Y ++ liftAt 4 Y.length X)]
    | l => [.ov (joinC l) X]
  | .mk a x v => match a.can with
    | [.mk l y u] => if x = y then [.mk l x (u+v+1)] else [.mk (.mk l y u) x v]
    | l => [.mk (joinC l) x v]

def stps : List Sp := [.eps,ins0,ins1]
def lets : List Pat := [[],[nodeRow 3 4],[nodeRow 3 4,nodeRow 4 5],[nodeRow 3 4,nodeRow 3 5],[nodeRow 3 4,nodeRow 4 5,nodeRow 5 6],[nodeRow 3 4,nodeRow 4 5,nodeRow 3 6],[nodeRow 3 4,nodeRow 4 5,nodeRow 4 6]]
def pths : ℕ → List (List Dir)
  | 0 => [[]]
  | n+1 => [] :: (pths n).flatMap fun p => [Dir.l::p,Dir.r::p,Dir.c::p,Dir.s::p]
def ats : List Wd := (stps.map .one) ++ [Wd.put .eps sd,.put ins1 sd] ++ (stps.take 1).flatMap fun s => lets.map fun X => .sm s X 9
def sh1 (w : Wd) : List Wd := [Wd.cap .eps w,.inn .eps w] ++ (lets.drop 1).map (fun X => Wd.ovr .eps w X 9)
def shM (w : Wd) : List Wd := (pths 4).flatMap fun p => if (w.dS p).isSome then [Wd.mk .eps w p 0,Wd.mk .eps w p 1] else []
def wN : ℕ → List Wd
  | 0 => []
  | 1 => [Wd.one .eps,.one ins1,.put .eps sd,.sm .eps [nodeRow 3 4] 9,.sm .eps [nodeRow 3 4,nodeRow 4 5] 9,.sm .eps [] 9]
  | n+1 => ((wN n).flatMap fun w => sh1 w ++ shM w) ++ (List.range n).flatMap fun k =>
      if h : k+1 < n+1 ∧ n-k < n+1 then (wN (k+1)).flatMap fun a => (wN (n-k)).map fun b => .cat a b else []
#eval (List.range 5).map fun n => (wN n).length
#eval lets.map fun X => (smallG 9 X).isSome
def ok (w : Wd) (j : ℕ) : Bool := decide (w.tags j = (marks (w.den j) j ⟨[],none⟩).1)
#eval (List.range 5).map fun n => ((wN n).filter fun w => !(ok w 9)).length
def fm : Std.HashMap String (List Wd) := ((wN 1)++(wN 2) ++ (wN 3)++(wN 4)).foldl (fun m w => let k := toString (w.den 9); m.insert k (w::(m.getD k []))) {}
#eval (fm.size,(fm.toList.map fun x => x.2.length).foldl max 0)
#eval (fm.toList.filter fun x => match x.2 with
  | [] => false
  | w::l => l.any fun v => (w.core 9).can ≠ (v.core 9).can).length
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
