import LogicUnity.CrossRepo.RoadCrossRootTreeAll
/-!
# CROSS-ROOT: a structural embedding on the trees of the recursive class

`Tr.le s t`: the tree `s` embeds in the tree `t`. The relation is computed by recursion on the syntax of
`t`. A tree may go down into every subtree: the base, the parts of a step, the letters. A word may go down only
into words (`Wd.le`), never through a step or a letter into a word of that part. The markers (the step written at a
closing and at a row, the part named by `big`) are not compared, since they are not on the tape.

Leaves: `src` and leaves that the Mixed parser reads are compared by the covering `Mixed.Cover` of
their sources; the other leaves and the small letters by a homeomorphic embedding of the terms (`Tm`) that the
reader `expo` returns.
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

/-! ## Small terms -/

/-- Embedding of notations below `ε₀`, as trees; the coefficients are compared as numbers. -/
def oLe (a : ONote) : ONote → Bool
  | .zero => match a with
    | .zero => true
    | _ => false
  | .oadd e n r => (oLe a e || oLe a r) || match a with
    | .zero => true
    | .oadd e' n' r' => (oLe e' e && decide (n' ≤ n)) && oLe r' r

/-- Embedding of the terms of the reader. -/
def tmLe (a : Compose.Tm) : Compose.Tm → Bool
  | .z => match a with
    | .z => true
    | _ => false
  | .pw e r => (tmLe a e || tmLe a r) || match a with
    | .z => true
    | .pw e' r' => tmLe e' e && tmLe r' r
    | .ep _ _ => false
  | .ep f r => tmLe a r || match a with
    | .z => true
    | .pw _ _ => false
    | .ep f' r' => oLe f'.1 f.1 && tmLe r' r

/-! ## Leaves -/

/-- The term of a small letter, by the reader. -/
def smTm (n : ℕ) (X : Pat) : Option Compose.Tm :=
  Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) (X.length+1) X

inductive Bas
  | mix (p : Mixed)
  | tm (A : Option Compose.Tm)

/-- What a leaf says: a Mixed source, or a term. -/
def leafB (n : ℕ) (U : Pat) : Bas :=
  match Mixed.Parse.decode (epsStep 5) (stem ++ U) with
  | some p => .mix p
  | none => .tm (smTm n U)

def smLe : Option Compose.Tm → Option Compose.Tm → Bool
  | some A, some B => tmLe A B
  | none, none => true
  | _, _ => false

def Bas.le : Bas → Bas → Bool
  | .mix p, .mix q => Mixed.test p q
  | .tm A, .tm B => smLe A B
  | _, _ => false

/-- The leaves of the syntax. -/
def Tr.bas : Tr → Option Bas
  | .leaf U n => some (leafB n U)
  | .src p => some (.mix p.term)
  | _ => none

def basLe : Option Bas → Bas → Bool
  | some a, b => a.le b
  | none, _ => false

/-! ## The embedding -/

/-- `opn` below `cls` below `inn`. -/
def opLe : Op → Op → Bool
  | .opn, _ => true
  | .cls, .opn => false
  | .cls, _ => true
  | .inn, .inn => true
  | .inn, _ => false

/-- Rows to a cut: the number of enclosing starts first, then the number of rows, earlier rows included. -/
def cutLe : Option (ℕ × ℕ) → ℕ → Option (ℕ × ℕ) → ℕ → Bool
  | some m, v, some m', v' => decide (m.1 < m'.1) || (decide (m.1 = m'.1) && decide (m.2+v ≤ m'.2+v'))
  | none, _, none, _ => true
  | _, _, _, _ => false

mutual
/-- **The embedding of trees.** -/
def Tr.le (s : Tr) : Tr → Bool
  | .leaf U n => basLe s.bas (leafB n U)
  | .src p => basLe s.bas (.mix p.term)
  | .stub V => Tr.le s V || match s with
    | .stub U => Tr.le U V
    | _ => false
  | .row o' V _ w' => (Tr.le s V || Tr.inW s w') || match s with
    | .row o U _ w => (opLe o o' && Tr.le U V) && Wd.le w w'
    | .big o U _ _ w => (opLe o o' && Tr.le U V) && Wd.le w w'
    | _ => false
  | .big o' V _ _ w' => (Tr.le s V || Tr.inW s w') || match s with
    | .row o U _ w => (opLe o o' && Tr.le U V) && Wd.le w w'
    | .big o U _ _ w => (opLe o o' && Tr.le U V) && Wd.le w w'
    | _ => false
termination_by structural t => t
/-- The tree embeds in a part of the step. -/
def Tr.inS (s : Tr) : Sp → Bool
  | .eps => false
  | .ins _ p q => Tr.le s p || Tr.le s q
termination_by structural t => t
/-- The tree embeds in a part or a letter of the word. -/
def Tr.inW (s : Tr) : Wd → Bool
  | .one t => Tr.inS s t
  | .put t X => Tr.inS s t || Tr.le s X
  | .sm t _ _ => Tr.inS s t
  | .cat a b => Tr.inW s a || Tr.inW s b
  | .cap _ a => Tr.inW s a
  | .inn _ a => Tr.inW s a
  | .ptr _ a b => Tr.inW s a || Tr.inW s b
  | .ovr _ a _ _ => Tr.inW s a
  | .nst _ a b c => (Tr.inW s a || Tr.inW s b) || Tr.inW s c
  | .hi _ a _ => Tr.inW s a
  | .mk _ a _ _ => Tr.inW s a
termination_by structural t => t
/-- Steps: the ε-step is below every step; stage, position and coefficient grow. -/
def Sp.le (s : Sp) : Sp → Bool
  | .eps => match s with
    | .eps => true
    | _ => false
  | .ins i' p' q' => match s with
    | .eps => true
    | .ins i p q => (decide (i ≤ i') && Tr.le p p') && Tr.le q q'
termination_by structural t => t
/-- **The embedding of words.** -/
def Wd.le (e : Wd) : Wd → Bool
  | .one t' => match e with
    | .one t => Sp.le t t'
    | _ => false
  | .put t' X' => match e with
    | .one t => Sp.le t t'
    | .put t X => Sp.le t t' && Tr.le X X'
    | _ => false
  | .sm t' X' n' => match e with
    | .one t => Sp.le t t'
    | .sm t X n => Sp.le t t' && smLe (smTm n X) (smTm n' X')
    | _ => false
  | .cat a' b' => (Wd.le e a' || Wd.le e b') || match e with
    | .cat a b => Wd.le a a' && Wd.le b b'
    | _ => false
  | .cap _ a' => Wd.le e a' || match e with
    | .cap _ a => Wd.le a a'
    | _ => false
  | .inn _ a' => Wd.le e a' || match e with
    | .inn _ a => Wd.le a a'
    | _ => false
  | .ptr _ a' b' => (Wd.le e a' || Wd.le e b') || match e with
    | .ptr _ a b => Wd.le a a' && Wd.le b b'
    | _ => false
  | .ovr _ a' X' n' => Wd.le e a' || match e with
    | .ovr _ a X n => Wd.le a a' && smLe (smTm n X) (smTm n' X')
    | _ => false
  | .nst _ a' b' c' => ((Wd.le e a' || Wd.le e b') || Wd.le e c') || match e with
    | .nst _ a b c => (Wd.le a a' && Wd.le b b') && Wd.le c c'
    | _ => false
  | .hi _ a' N' => Wd.le e a' || match e with
    | .hi _ a N => decide (N ≤ N') && Wd.le a a'
    | _ => false
  | .mk _ a' p' v' => Wd.le e a' || match e with
    | .mk _ a p v => cutLe (a.dS p) v (a'.dS p') v' && Wd.le a a'
    | _ => false
termination_by structural t => t
end

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
