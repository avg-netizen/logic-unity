import MixRead

/-!
# CROSS-ROOT: a fast reader for rows over mixed words

Reads the word from left to right with a stack, each part with its own step; a closing takes the
largest step below it as its own. The reader is unproved; its answer is checked (`mixF_sound`).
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
variable {U : Pat} {E : Desc} {n : ℕ}

abbrev Key := ℕ × Syn × Syn

def keyVal (k : Key) : Option (ℕ × Expr × Expr) :=
  (k.2.1.desc.bind asExpr).bind fun u => (k.2.2.desc.bind asExpr).map fun v => (k.1,u,v)

def keyLt (a b : Key) : Bool :=
  match keyVal a, keyVal b with
  | some (i,u,v), some (j,u',v') => decide (i < j) || (decide (i = j) && (cmpExpr u u' == .lt ||
      (cmpExpr u u' == .eq && cmpExpr v v' == .lt)))
  | _, _ => false

def sameKey (a b : Key) : Bool := a.1 == b.1 && a.2.1.rows == b.2.1.rows && a.2.2.rows == b.2.2.rows

/-- The keys of a word made of `low` and `lowCap` parts. -/
def MW.keys : MW → List Key
  | .top _ => []
  | .low i p q _ => [(i,p,q)]
  | .lowCap i p q _ => [(i,p,q)]
  | .cat a b => a.keys ++ b.keys
  | .cap a => a.keys

def MW.big (e : MW) : Option Key := match e.keys with
  | [] => none
  | k::t => some (t.foldl (fun a b => if keyLt a b then b else a) k)

/-- Take `k` as the largest step. -/
def MW.retop (k : Key) : MW → MW
  | .low i p q e => if sameKey k (i,p,q) then .top e else .low i p q e
  | .lowCap i p q a => if sameKey k (i,p,q) then .cap a else .lowCap i p q a
  | .cat a b => .cat (a.retop k) (b.retop k)
  | e => e

def catM : List (ℕ × MW) → Option MW
  | [] => none
  | (_,w)::t => some (t.foldl (fun a b => .cat b.2 a) w)

/-- The inscribed steps that can start at slot `j`, with their lengths. -/
def stepsAt (g : Pat → Option Syn) (j : ℕ) (S : Pat) : List (Key × ℕ) :=
  (List.range (S.length/6+1)).flatMap fun i =>
    let t := (lifted epsStep i j).length
    if S.take t = lifted epsStep i j then
      (List.range (S.length-(t+4))).flatMap fun v =>
        let V := unrel (j+t+2) 2 ((S.drop (t+4)).take (v+1))
        if headOK V && headOK (unrel (j+t) (5+v) ((S.drop (t+5+v)).take 1)) then
          match g V with
          | none => []
          | some p => if isPure p then
              (List.range (S.length-(t+5+v))).filterMap fun w =>
                let W := unrel (j+t) (5+v) ((S.drop (t+5+v)).take (w+1))
                if !nextOK (j+t+6+v+w) (S.drop (t+6+v+w)) then none else
                  (g W).bind fun q => if isPure q then some ((i,p,q),t+6+v+w) else none
            else []
        else []
    else []

def scanM (n : ℕ) (g : Pat → Option Syn) : ℕ → ℕ → Pat → List (ℕ × MW) → Option MW
  | 0, _, _, _ => none
  | _+1, _, [], st => catM st
  | f+1, pos, r::rs, st =>
    let a := r.1.getD 3 0
    if r = nodeRow a pos ∧ st.any (fun p => p.1 == a) then
      (catM (st.takeWhile fun p => decide (a ≤ p.1))).bind fun w => w.big.bind fun k =>
        scanM n g f (pos+1) rs ((a,.lowCap k.1 k.2.1 k.2.2 (w.retop k))::
          st.dropWhile fun p => decide (a ≤ p.1))
    else
      (stepsAt g pos (r::rs)).findSome? fun x =>
        let k := x.1
        let l := x.2
        let rest := (r::rs).drop l
        (scanM n g f (pos+l) rest ((pos,.low k.1 k.2.1 k.2.2 .one)::st)).orElse fun _ =>
          (List.range rest.length).findSome? fun x =>
            let X := unrel pos l (rest.take (x+1))
            if headOK X && nextOK (pos+l+x+1) (rest.drop (x+1)) then
              if (smallG n X).isSome then scanM n g f (pos+l+x+1) (rest.drop (x+1))
                ((pos,.low k.1 k.2.1 k.2.2 (.sm X n))::st)
              else (g X).bind fun s => if isPure s then
                scanM n g f (pos+l+x+1) (rest.drop (x+1)) ((pos,.low k.1 k.2.1 k.2.2 (.put s))::st)
                else none
            else none

def guessM (n : ℕ) (U : Pat) : Option MRow :=
  let g := guess n (U.length+1)
  let len := U.length
  let mk := fun (o : Op) (m : ℕ) (S : Pat) => (g (U.take m)).bind fun B =>
    (scanM n g (S.length+1) (4+m) S []).bind fun w => w.big.map fun k =>
      (⟨o,B,k.1,k.2.1,k.2.2,w.retop k⟩ : MRow)
  let a := (U.getLast?.map fun r => r.1.getD 3 0).getD 0
  if U.getLast? = some (nodeRow a (3+len)) then
    (if a = 2+len then
      let b := ((U.dropLast).getLast?.map fun r => r.1.getD 3 0).getD 0
      mk .inn (b-4) ((U.take (len-2)).drop (b-4)) else none).orElse fun _ =>
    mk .cls (a-4) (U.dropLast.drop (a-4))
  else none

def mixF (n : ℕ) (U : Pat) : Option Desc :=
  (guessM n U).bind fun s => if s.rows = U then s.desc else none

theorem mixF_tree (h : mixF n U = some E) : ∃ s : MRow, s.rows = U ∧ s.desc = some E := by
  obtain ⟨s,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next e => exact ⟨s,e,h⟩
  next => cases h

/-- The answer of the fast reader is right. -/
theorem mixF_sound (h : mixF n U = some E) : Reads U E := by
  obtain ⟨s,e,h⟩ := mixF_tree h
  exact e ▸ s.reads h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
