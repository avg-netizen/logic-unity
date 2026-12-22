import LogicUnity.CrossRepo.RoadRankCSix
import LogicUnity.TrackA.RawRank3
/-! Evidence for the residual, second and last run (not a proof, not part of the law).
Same question and same walk as `Check2.lean`, from the patterns `pat3 (theta k)`, k = 1, 2
(`p_ep` with k transfer rows, rank `φ(k+1, 0)`, `raw_rank_theta`).  Halting condition: one
run, 80 steps for each of the two patterns. -/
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

def caseOK (a b : Pat) : Bool :=
  match Raw.case a, Raw.case b with
  | .M, .M => true
  | .limit, .limit => true
  | .del, .del => true
  | .successor, .limit => true
  | .zero, _ => true
  | _, _ => false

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

#eval (moved (pat3 (LogicUnity.TrackA.theta 1))).drop 16
#eval ((moved (pat3 (LogicUnity.TrackA.theta 2))).all fun r => r.1.length ≤ 6)
#eval walk 80 (pat3 (LogicUnity.TrackA.theta 1)) (0, true, 0, 0, 0, 0)
#eval walk 80 (pat3 (LogicUnity.TrackA.theta 2)) (0, true, 0, 0, 0, 0)
