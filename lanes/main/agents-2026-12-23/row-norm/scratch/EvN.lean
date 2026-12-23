import LogicUnity.CrossRepo.RoadCrossRootOpsCoefFun
open LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def pwN (f : NONote) : NONote := ⟨ONote.oadd f.1 1 0,by haveI := f.2; exact ONote.NF.oadd_zero _ _⟩
def nn (n : ℕ) : NONote := NONote.ofNat n
def fsL : List NONote := ((List.range 6).map nn) ++ (do let a ← List.range 5; let b ← List.range 4; let c ← List.range 3; if a = 0 then [] else pure (pwN (nn a) + ((List.range c).foldl (fun x _ => x + pwN (nn 1)) (nn 0)) + nn b))
partial def sh (t : Tm) : String := match t with
  | .z => "0"
  | .pw .z .z => "1"
  | .pw e .z => "w^(" ++ sh e ++ ")"
  | .pw e r => "w^(" ++ sh e ++ ")+" ++ sh r
  | .ep f .z => "e_{" ++ f.1.toString ++ "}"
  | .ep f r => "e_{" ++ f.1.toString ++ "}+" ++ sh r
def le (a b : Tm) : Bool := cmp a b != .gt
def ok (e r : Tm) : Bool := match split r with | none => true | some (e',_) => le e' e
#eval fsL.map fun f => (f.1.toString,(pTape (.ep f .z)).length)
def grow (N : ℕ) (S : Array Tm) : Array Tm := Id.run do
  let mut R := S
  for e in S do
    let le := (pTape e).length
    if le + 1 ≤ N then
      for r in S do
        if ok e r && rowsT r + 1 + le ≤ N then
          let t := cons e r
          if !(R.any fun x => cmp x t == .eq) then R := R.push t
  return R
def start (N : ℕ) : Array Tm := ((Tm.z :: fsL.map (fun f => .ep f .z)).filter fun t => rowsT t ≤ N).toArray
def best (S : Array Tm) (p : Tm → Bool) : Tm := S.foldl (fun b t => if p t && cmp b t == .lt then t else b) .z
def full (N : ℕ) : Array Tm := Id.run do
  let mut S := start N
  for _ in [0:N] do
    let R := grow N S
    if R.size == S.size then return S
    S := R
  return S
def S9 := full 9
def exT : Tm → Option Tm
  | .pw e .z => some e
  | .ep f .z => some (.ep f .z)
  | _ => none
#eval (S9.filterMap fun t => (exT t).map fun e => (sh t,rowsT t,rowsT (cons (cons' e) .z))).filter fun x => x.2.2 ≠ x.2.1+1
