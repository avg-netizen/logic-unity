import LogicUnity.CrossRepo.RoadRankCSix
/-! Evidence for the residual (not a proof, not part of the law).

Question: do Qi's raw operations commute with moving a pattern under the first tail row?
The move: keep the 16 rows `tape nil`; send every index `≥ 3` of the rows after `base` up by
14; a root row `(0,1,2,j,j+1)/2` becomes the limit row `(0,1,2,11,j+14,j+15)/3`.

Halting condition: one run.  One walk from `p_ep` (rank `ε₀`, `raw_rank_pEp`) of at most 80
steps, following `M` at a transient pattern, `E 1` at a limit pattern, and dropping the last
row otherwise; at each step the two patterns must correspond and the cases must match
(absolute `successor` against `limit` with parent 11 under the tail).  The first limit step
also compares `E 2`. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open BOPath BOPath.Above.Product PointerCover.Stack RoadRankA RoadRankC

def tape (x : F) : Pat :=
  stem ++ (factorRows ++ (epsStep (slot factorRows) ++
    (RoadRankA.tail (slot factorRows) (slot factorRows+2) ++
      enc x (slot factorRows+2) (slot factorRows+2+6))))

def up (x : ℕ) : ℕ := if x < 3 then x else x+14

def reloc (r : Row × ℕ) : Row × ℕ :=
  match r with
  | ([0,1,2,j,k],2) => ([0,1,2,11,up j,up k],3)
  | (s,l) => (s.map up,l)

def moved (a : Pat) : Pat := tape .nil ++ (a.drop 2).map reloc

def pEpAbs : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),
  ([3,4,5,6],1),([0,1,2,5,6,7],3)]

def caseOK (a b : Pat) : Bool :=
  match Raw.case a, Raw.case b with
  | .M, .M => true
  | .limit, .limit => true
  | .del, .del => true
  | .successor, .limit => true
  | .zero, _ => true
  | _, _ => false

/-- Returns (steps done, every step corresponded, cases met as counts M/limit/successor/del). -/
def walk : ℕ → Pat → ℕ × Bool × ℕ × ℕ × ℕ × ℕ → ℕ × Bool × ℕ × ℕ × ℕ × ℕ
  | 0, _, acc => acc
  | fuel+1, a, (n, ok, cm, cl, cs, cd) =>
    let b := moved a
    if !caseOK a b then (n, false, cm, cl, cs, cd) else
    match Raw.case a with
    | .zero => (n, ok, cm, cl, cs, cd)
    | .M =>
      match Raw.M a, Raw.M b with
      | some a', some b' => if b' = moved a' then walk fuel a' (n+1, ok, cm+1, cl, cs, cd)
                            else (n, false, cm, cl, cs, cd)
      | _, _ => (n, false, cm, cl, cs, cd)
    | .limit =>
      match Raw.E a 1, Raw.E b 1 with
      | some a', some b' => if b' = moved a' then walk fuel a' (n+1, ok, cm, cl+1, cs, cd)
                            else (n, false, cm, cl, cs, cd)
      | _, _ => (n, false, cm, cl, cs, cd)
    | .successor => walk fuel a.dropLast (n+1, ok, cm, cl, cs+1, cd)
    | .del => walk fuel a.dropLast (n+1, ok, cm, cl, cs, cd+1)

#eval (moved pEpAbs).drop 16
#eval (Raw.E pEpAbs 2, Raw.E (moved pEpAbs) 2) |> fun (x, y) => decide (y = x.map moved)
#eval walk 80 pEpAbs (0, true, 0, 0, 0, 0)
