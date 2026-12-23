import LogicUnity.CrossRepo.RoadCrossRootFastTab
import LogicUnity.CrossRepo.RoadCrossRootWqoForm

/-!
# CROSS-ROOT: the reader of the recursive class with a memory

The text of `readL` (`LeafRun`) as a program: every answer about a tape, a small block, or a word at a place is kept in a table.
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

open BOGainMultiplication (stub)

/-! ## The state -/

/-- `(b, h, k, j, S)`: a word; `k` is the number of the step in the list. -/
abbrev WKey := Bool × Option Pat × ℕ × ℕ × Pat
/-- `(h, k, j, S, a)`: a word with a cut at `a`. -/
abbrev TKey := Option Pat × ℕ × ℕ × Pat × ℕ
abbrev AKey := Option Bool × TKey
/-- The answers for the depths. -/
abbrev AVal := List (ℕ × Cnf)
/-- The answers for the depths and the numbers of rows. -/
abbrev TVal := List ((ℕ × ℕ) × Cnf)

instance placeDec : DecidableEq (ℕ × ℕ × Pat) := instDecidableEqProd
instance placeDec' : DecidableEq (ℕ × ℕ × Pat × ℕ) := instDecidableEqProd
instance wantDec : DecidableEq (Option Pat × ℕ × ℕ × Pat) := instDecidableEqProd
instance wantDec' : DecidableEq (Option Pat × ℕ × ℕ × Pat × ℕ) := instDecidableEqProd
instance wkeyDec : DecidableEq WKey := instDecidableEqProd
instance akeyDec : DecidableEq AKey := instDecidableEqProd

def patC (S : Pat) : ℕ := S.foldl (fun h r => (h*5 + r.1.sum) % 4096) S.length
instance : Code Pat := ⟨patC⟩
instance : Code WKey := ⟨fun x => x.2.2.2.1*64+x.2.2.2.2.length⟩
instance : Code TKey := ⟨fun x => x.2.2.1*64+x.2.2.2.1.length⟩
instance : Code AKey := ⟨fun x => x.2.2.2.1*64+x.2.2.2.2.1.length⟩

structure Mem where
  rd : Tab Pat (Option Desc)
  sm : Tab Pat (Option NONote)
  wd : Tab WKey (Option Cnf)
  ra : Tab AKey AVal
  rt : Tab TKey TVal
  /-- the number of calls -/
  tk : ℕ

abbrev PM := Prog Mem

/-- Look into a table; if the answer is not there, run and keep it. -/
def memo {ν : Type} (look : Mem → Option ν) (add : ν → Mem → Mem) (m : Unit → PM ν) : PM ν := fun s =>
  match look s with
  | some v => (v,{s with tk := s.tk+1})
  | none => let r := m () s; (r.1,add r.1 {r.2 with tk := r.2.tk+1})

/-- Run with empty tables for words. -/
def fresh {ν : Type} (m : PM ν) : PM ν := fun s =>
  let r := m {s with wd := .nil, ra := .nil, rt := .nil}
  (r.1,{r.2 with wd := s.wd, ra := s.ra, rt := s.rt})

/-! ## The programs -/
section
variable (lf : Pat → Option Desc) (sm : Pat → Option NONote)

def smM (X : Pat) : PM (Option NONote) := memo (fun s => s.sm.look X) (fun v s => {s with sm := s.sm.add X v}) (fun _ => ret (sm X))

def lift1 {α β : Type} (f : α → Option β) (a : α) : PM (Option β) := ret (f a)

/-- The rows of one step that go on after a row; `b`: that row had the entry `3`. -/
def runL (a : ℕ) : Bool → ℕ → Pat → ℕ
  | _, _, [] => 0
  | b, pos, r::U => if r ≠ stub pos ∧ inStep (some (a,b)) pos r = true then runL a (r.1.contains 3) (pos+1) U + 1 else 0

/-- The number of rows of the step at the head of the rows, `0` if there is none. -/
def stepL (j : ℕ) : Pat → ℕ
  | [] => 0
  | r::U => if r = stub j then runL j true (j+1) U + 1 else 0

/-- `lifted epsStep i j`, from the rows of the stage before: `6*i+2` rows, without repeated work. -/
def liftF : ℕ → ℕ → Pat
  | 0, j => epsStep j
  | i+1, j => let V := liftF i j; largeRows (fun _ => V) j
theorem liftF_eq (j : ℕ) : ∀ i, liftF i j = lifted epsStep i j
  | 0 => rfl
  | i+1 => by
    rw [liftF,liftF_eq j i,lifted,lifted,Function.iterate_succ_apply']; rfl
/-- The rows of a step with parts. -/
def stpF (i : ℕ) (P Q : Pat) (j : ℕ) : Pat := let V := liftF i j; inscribe (atBlock P) Q (fun _ => V) j
theorem stpF_eq (i : ℕ) (P Q : Pat) (j : ℕ) : stpF i P Q j = stp i P Q j := by rw [stpF,liftF_eq]; rfl
def SCand.stepF : SCand → ℕ → Pat
  | none, j => epsStep j
  | some x, j => stpF x.1 x.2.2.2.1 x.2.2.2.2 j
theorem SCand.stepF_eq (x : SCand) (j : ℕ) : x.stepF j = x.step j := by
  cases x with
  | none => rfl
  | some x => exact stpF_eq _ _ _ _

/-- The step at the head of `R`, of stage `i`, with a first part of `a` rows. -/
def stepAt (j : ℕ) (R : Pat) (i a : ℕ) : Option (Pat × Pat) :=
  let l := stepL j R
  let t := (liftF i j).length
  let P := unl (j+t-1) (j+t) ((R.drop (t+4)).take a)
  let Q := unl (j+t-3) (j+t+a) ((R.drop (t+4+a)).take (l-(t+4+a)))
  if t+4+a ≤ l ∧ R.take l = stpF i P Q j then some (P,Q) else none

theorem stepAt_def (j : ℕ) (R : Pat) (i a : ℕ) : stepAt j R i a =
    let l := stepL j R
    let t := (lifted epsStep i j).length
    let P := unl (j+t-1) (j+t) ((R.drop (t+4)).take a)
    let Q := unl (j+t-3) (j+t+a) ((R.drop (t+4+a)).take (l-(t+4+a)))
    if t+4+a ≤ l ∧ R.take l = stp i P Q j then some (P,Q) else none := by
  unfold stepAt; simp only [liftF_eq,stpF_eq]

def candM (gM : Pat → PM (Option Desc)) (j : ℕ) (R : Pat) : PM (Option Cand) :=
  fst1 (fun i => let L := liftF i j; if R.take L.length = L then
    fst1 (fun a => match stepAt j R i a with
      | none => ret none
      | some (P,Q) => (gM P).bnd fun E => (gM Q).bnd fun F =>
          ret ((asExpr E).bind fun u => (asExpr F).map fun v => (i,u,v,P,Q))) (List.range (stepL j R))
    else ret none) (List.range (stepL j R/6+1))

def candsM (gM : Pat → PM (Option Desc)) (j : ℕ) (S : Pat) : PM (List Cand) :=
  allL (fun t => (candM gM (j+t) (S.drop t)).next fun x => ret x.toList) (List.range S.length)

def atomM (gM : Pat → PM (Option Desc)) (D : Desc) (h : Option Pat) (k : SKey) (x : SCand) (j : ℕ) (S : Pat) : PM (Option Cnf) :=
  let Y := x.stepF j
  if S = Y then ret (if wants h (fun Y => x.has Y) = true then absorbS D k x.key [(none,0)] else none)
  else
    let X := unl (j-3) (j-4+Y.length) (S.drop Y.length)
    if S = Y ++ relabel (j-3) (j-4+Y.length) X then
      (if wants h (fun Y => x.has Y || decide (X = Y)) = true then
        (gM X).bnd fun E => ret ((asExpr E).bind fun w => absorbS D k x.key [(some w,0)]) else ret none).els fun _ =>
      if wants h (fun Y => x.has Y) = true then
        (smM sm X).bnd fun f => ret (absorbS D k x.key [(none,f)]) else ret none else ret none

/-- A key with its number. -/
abbrev NKey := ℕ × SKey
/-- A step with its number. -/
abbrev NCand := SCand × ℕ
def NCand.key (x : NCand) : NKey := (x.2,x.1.key)

abbrev Rec := Bool → Option Pat → NKey → ℕ → Pat → PM (Option Cnf)

def spM (rec : Option Pat → ℕ → Pat → PM (Option Cnf)) : List ℕ → Option Pat → ℕ → Pat → PM (Option Cnf)
  | [], _, _, _ => ret none
  | [s], h, j, R => if s = j then rec h j R else ret none
  | s::s'::t, h, j, R => if s = j ∧ j ≤ s' ∧ s' ≤ j+R.length then fst1 (fun u =>
      (rec u.1 j (R.take (s'-j))).bnd fun a =>
        (spM rec (s'::t) u.2 s' (R.drop (s'-j))).bnd fun b => ret (some (cnfAdd a b))) (splits h) else ret none

/-- The first answer for every place. -/
def heads {κ : Type} [DecidableEq κ] : List (κ × Cnf) → List (κ × Cnf)
  | [] => []
  | x::t => x :: (heads t).filter fun y => decide (y.1 ≠ x.1)

/-- The value found for a place. -/
def at? {κ : Type} [DecidableEq κ] (l : List (κ × Cnf)) (i : κ) : Option Cnf := (l.find? fun x => decide (x.1 = i)).map Prod.snd

/-- Close a sum. -/
def shutC (D : Desc) (k k' : SKey) (f : NONote) (c : Cnf) : Option Cnf :=
  if c.isEmpty = true then none else absorbS D k k' (cnfMulPow c f)

/-- Continue with the value, if there is one. -/
def Prog.sel {σ α β : Type} (m : Prog σ (Option α)) (f : α → Prog σ (List β)) : Prog σ (List β) :=
  m.next fun r => match r with
    | none => ret []
    | some a => f a

def raM (rec : Option Pat → NKey → ℕ → Pat → PM (Option Cnf)) (cs : List NCand) (D : Desc) :
    ℕ → Option Bool → Option Pat → NKey → ℕ → Pat → ℕ → PM AVal
  | 0, _, _, _, _, _, _ => ret []
  | f+1, o, h, k, j, S, a =>
    memo (fun s => s.ra.look (o,h,k.1,j,S,a)) (fun v s => {s with ra := s.ra.add (o,h,k.1,j,S,a) v}) fun _ =>
    (if o ≠ none ∧ j ≤ a ∧ a ≤ j+S.length then (fst1 (fun u =>
      (rec u.1 k j (S.take (a-j))).bnd fun x => (rec u.2 k a (S.drop (a-j))).bnd fun y => ret (some (cnfAdd x y))) (splits h)).sel
        fun c => ret [(0,c)]
      else ret []).next fun l1 =>
    (allL (fun m => if m = 0 then ret [] else allL (fun u =>
      (rec u.2 k (j+m) (S.drop m)).sel fun y =>
        (raM rec cs D f o u.1 k j (S.take m) a).next fun l => ret (l.map fun x => (x.1,cnfAdd x.2 y))) (splits h)) (List.range S.length)).next fun l2 =>
    (if o = none then ret [] else allL (fun m => if m = 0 then ret [] else allL (fun u =>
      (rec u.1 k j (S.take m)).sel fun x =>
        (raM rec cs D f (some false) u.2 k (j+m) (S.drop m) a).next fun l => ret (l.map fun y => (y.1,cnfAdd x y.2))) (splits h)) (List.range S.length)).next fun l3 =>
    (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
      allL (fun x => (raM rec cs D f (some true) h x.key j S.dropLast a).next fun l =>
        ret (l.filterMap fun c => (shutC D k.2 x.1.key nOne c.2).map fun c' => (if o = some false then c.1+1 else c.1,c'))) cs
    else ret []).next fun l4 => ret (heads (l1 ++ l2 ++ l3 ++ l4))

def rtM (rec : Option Pat → NKey → ℕ → Pat → PM (Option Cnf)) (cs : List NCand) (D : Desc) :
    ℕ → Option Pat → NKey → ℕ → Pat → ℕ → PM TVal
  | 0, _, _, _, _, _ => ret []
  | f+1, h, k, j, S, a =>
    memo (fun s => s.rt.look (h,k.1,j,S,a)) (fun v s => {s with rt := s.rt.add (h,k.1,j,S,a) v}) fun _ =>
    (allL (fun m => if m = 0 then ret [] else allL (fun u =>
      (rec u.2 k (j+m) (S.drop m)).sel fun y =>
        (rtM rec cs D f u.1 k j (S.take m) a).next fun l => ret (l.map fun x => (x.1,cnfAdd x.2 y))) (splits h)) (List.range S.length)).next fun l1 =>
    (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
      allL (fun x => (raM rec cs D (f+1) (some true) h x.key j S.dropLast a).next fun l =>
        (rtM rec cs D f h x.key j S.dropLast a).next fun l' =>
        ret ((heads (l.map (fun c => ((c.1,0),c.2)) ++ l')).filterMap fun c => (shutC D k.2 x.1.key nOne c.2).map fun c' => (c.1,c'))) cs
      else ret []).next fun l2 =>
    (allL (fun q =>
      if S = S.take q ++ rowsTo a (j+q) (S.length-q-1+1) then
        allL (fun x => (rtM rec cs D f h x.key j (S.take q) a).next fun l =>
          ret (l.filterMap fun c => (shutC D k.2 x.1.key (rpN c.1.1 (c.1.2+(S.length-q-1))) c.2).map fun c' =>
            ((c.1.1,c.1.2+(S.length-q-1+1)),c'))) cs
      else ret []) (List.range S.length)).next fun l3 => ret (heads (l1 ++ l2 ++ l3))

/-- The places where an inscription can begin. -/
def cutO (j : ℕ) (S : Pat) : List ℕ := (List.range S.length).filter fun m =>
  decide (S = S.take m ++ relabel (j-3) (j-4+m) (unl (j-3) (j-4+m) (S.drop m)))
/-- The places of the first cut of a nested closing. -/
def cutN (j : ℕ) (S : Pat) : List ℕ :=
  let T := S.dropLast
  let R := T.dropLast.dropLast
  (List.range R.length).filter fun q => decide (T = R ++ [nodeRow (j+q) (j+R.length)] ++ [nodeRow j (j+R.length+1)])
/-- The rows of closings from the place `q` on. -/
def heads3 (S : Pat) (q : ℕ) : List ℕ := (S.drop q).map fun r => r.1.getD 3 0
/-- The places where a list of closings can begin. -/
def cutH (j : ℕ) (S : Pat) : List ℕ := (List.range S.length).filter fun q =>
  decide (3 ≤ (heads3 S q).length ∧ S = S.take q ++ zr (heads3 S q).dropLast (j+q) ++
          [nodeRow ((heads3 S q).getLastD 0) (j+q+((heads3 S q).length-1))])
/-- The places where rows to one cut can begin. -/
def cutR (j : ℕ) (S : Pat) : List ℕ := (List.range S.length).filter fun q =>
  decide (S = S.take q ++ rowsTo ((S.getLastD ([],0)).1.getD 3 0) (j+q) (S.length-q-1+1))

def shutM (rec : Rec) (cs : List NCand) (D : Desc)
    (b : Bool) (h : Option Pat) (k : NKey) (j : ℕ) (S : Pat) : PM (Option Cnf) :=
  let mo := cutO j S
  let mn := cutN j S
  let mh := cutH j S
  let mr := cutR j S
  fst1 (fun x => if b = true ∧ sameS k.2 x.1.key = false then ret none else
    let fin := fun (c : Cnf) (f : NONote) => (ret (shutC D k.2 x.1.key f c) : PM (Option Cnf))
    let T := S.dropLast
    let W := T.dropLast
    (if S = T ++ [nodeRow j (j+T.length)] then (rec false h x.key j T).bnd fun c => fin c nOne
      else ret none).els fun _ =>
    (if T = W ++ [nodeRow j (j+W.length)] then
      (if S = T ++ [nodeRow (j+W.length) (j+W.length+1)] then
        (rec false h x.key j W).bnd fun c => fin c omegaNote else ret none).els fun _ =>
      fst1 (fun q =>
        if S = T ++ [nodeRow (j+q) (j+W.length+1)] then fst1 (fun t =>
          (rec false t.1 x.key j (W.take q)).bnd fun a =>
            (rec false t.2 x.key (j+q) (W.drop q)).bnd fun b => fin (cnfAdd a b) omegaNote) (splits h)
        else ret none) (List.range W.length)
    else ret none).els fun _ =>
    (fst1 (fun m => (rec false h x.key j (S.take m)).bnd fun c =>
        (smM sm (unl (j-3) (j-4+m) (S.drop m))).bnd fun f => if f = 0 then ret none else fin c f) mo).els fun _ =>
    let R := W.dropLast
    (fst1 (fun q => fst1 (fun p =>
          if S = T ++ [nodeRow (j+q+p) (j+R.length+2)] then
            fst1 (fun t => fst1 (fun u =>
              (rec false u.1 x.key j (R.take q)).bnd fun a =>
                (rec false u.2 x.key (j+q) ((R.drop q).take p)).bnd fun b =>
                  (rec false t.2 x.key (j+q+p) ((R.drop q).drop p)).bnd fun c =>
                    fin (cnfAdd (cnfAdd a b) c) towNote) (splits t.1)) (splits h)
          else ret none) (List.range (R.drop q).length)) mn).els fun _ =>
    (fst1 (fun q => (spM (fun h j S => rec false h x.key j S) ((heads3 S q).dropLast.reverse ++ [(heads3 S q).getLastD 0]) h j
          (S.take q)).bnd fun c => fin c (towN ((heads3 S q).length-3))) mh).els fun _ =>
    fst1 (fun q =>
        (rtM (rec false) cs D (q+1) h x.key j (S.take q) ((S.getLastD ([],0)).1.getD 3 0)).next fun l => ret (if l.isEmpty = true then none else
          (List.range S.length).findSome? fun d => (List.range S.length).findSome? fun z =>
            (at? l (d,z)).bind fun c => shutC D k.2 x.1.key (rpN d (z+(S.length-q-1))) c)) mr) cs

def wordM (gM : Pat → PM (Option Desc)) (cs : List NCand) (D : Desc) : ℕ → Rec
  | 0, _, _, _, _, _ => ret none
  | f+1, b, h, k, j, S => if S.head? ≠ some (stub j) then ret none else
    memo (fun s => s.wd.look (b,h,k.1,j,S)) (fun v s => {s with wd := s.wd.add (b,h,k.1,j,S) v}) fun _ =>
    (fst1 (fun x => if b = true ∧ sameS k.2 x.1.key = false then ret none else
      atomM sm gM D h k.2 x.1 j S) cs).els fun _ =>
    (shutM sm (wordM gM cs D f) cs D b h k j S).els fun _ =>
    fst1 (fun m => if m = 0 then ret none else fst1 (fun t =>
      (wordM gM cs D f false t.1 k j (S.take m)).bnd fun a =>
        (wordM gM cs D f b t.2 k (j+m) (S.drop m)).bnd fun b => ret (some (cnfAdd a b))) (splits h)) (List.range S.length)

/-- Every step once. -/
def once : List (ℕ × Pat × Pat) → List Cand → List Cand
  | _, [] => []
  | l, x::t => if (x.1,x.2.2.2) ∈ l then once l t else x :: once ((x.1,x.2.2.2)::l) t

/-- The rows after the step at the head, up to `m` rows, as a letter. -/
def lettAt (j : ℕ) (R : Pat) (m : ℕ) : Option Pat :=
  let l := stepL j R
  let X := unl (j-3) (j-4+l) ((R.drop l).take m)
  if 0 < l ∧ relabel (j-3) (j-4+l) X = (R.drop l).take m then some X else none

/-- The rows that can be a part or a letter of the word. -/
def bounds (cs : List Cand) (j : ℕ) (S : Pat) : List Pat :=
  (cs.flatMap fun x => [x.2.2.2.1,x.2.2.2.2]) ++
  (List.range S.length).flatMap fun t => (List.range (S.length+1)).filterMap fun m => lettAt (j+t) (S.drop t) m

def rowM (gM : Pat → PM (Option Desc)) (o : Op) (D : Desc) (j : ℕ) (S : Pat) : PM (Option Desc) :=
  (candsM gM j S).next fun c =>
  let c := once [] c
  let cs : List NCand := (none :: c.map some).zipIdx
  (fresh (fst1 (fun x => (wordM sm gM cs D (S.length+1) (decide (o = .opn)) none x.key j S).bnd
    fun c => ret (finS o x.1.key D c)) cs)).els fun _ =>
  fst1 (fun X => (gM X).bnd fun E => match asExpr E with
    | none => ret none
    | some w =>
    if (cmpG D (pureD w) != .gt) = true then fresh (fst1 (fun x =>
      (if o = .opn then
        shutM sm (wordM sm gM cs (pureD w) (S.length+1)) cs (pureD w) true (some X) x.key j S
      else wordM sm gM cs (pureD w) (S.length+1) false (some X) x.key j S).bnd
        fun c => ret (finS o x.1.key (pureD w) c)) cs)
    else ret none) (bounds c j S).eraseDups

def readM : ℕ → Pat → PM (Option Desc)
  | 0, _ => ret none
  | k+1, U =>
    memo (fun s => s.rd.look U) (fun v s => {s with rd := s.rd.add U v}) fun _ =>
    (ret (lf U)).els fun _ => (ret (srcG U)).els fun _ =>
    (if U = innRows (U.take (U.length-3)) then
      (readM k (U.take (U.length-3))).bnd fun D => ret (some (D.add [(none,omegaNote)])) else ret none).els fun _ =>
    fst1 (fun m => (readM k (U.take m)).bnd fun D => fst1 (fun o => match cutOp o m U with
      | none => ret none
      | some S => rowM sm (readM k) o D (slot (U.take m)) S) [Op.opn,Op.cls,Op.inn]) (List.range U.length)

end

def Mem.start : Mem := ⟨.nil,.nil,.nil,.nil,.nil,0⟩

/-- The reader with a memory. -/
def runT (U : Pat) : Option Desc × Mem := readM (leafQ (budget U)) (smallQ (budget U)) (U.length+1) U .start

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
