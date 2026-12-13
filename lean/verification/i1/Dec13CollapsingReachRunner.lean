import LogicUnity.CrossRepo.StepwiseCarlsonReach
import Lean.Data.Json

/-! A small independent executable so the Python and Lean
implementations can be verified against the same input. -/
open Lean LogicUnity.CrossRepo.StepwiseCollapsingSyntax

def decodeCode : Nat → Json → Except String Code
  | 0,_ => .error "wire term exceeds input bound"
  | depth+1,j => do
    let a ← j.getArr?
    if a.isEmpty then return .zero
    else if a.size=3 then
      return .cons (←a[0]!.getNat?) (←decodeCode depth a[1]!) (←decodeCode depth a[2]!)
    else .error "wire term must be [] or [index,argument,rest]"

def encodeCode : Code → Json
  | .zero => Json.arr #[]
  | .cons i a r => Json.arr #[toJson i,encodeCode a,encodeCode r]

def encodeMaybe : Option Code → Json
  | none => Json.null
  | some x => encodeCode x

/-- The target grammar and the source cap are calculated once
per supplied code, not once per matrix cell. In particular an
absent cap is still absent, never a negative signed result. -/
def cachedRowOne (x y : Code) (targetCore : Bool) (sourceCap : Option Code) : Option Bool :=
  if !targetCore then none
  else sourceCap.map (fun cap=>x.cmp y != .gt && y.cmp cap != .gt)

theorem cachedRowOne_correct (x y : Code) :
    cachedRowOne x y y.core x.reach=x.rowOne y := by
  unfold cachedRowOne Code.rowOne
  split
  · rfl
  · cases x.reach <;> rfl

def runInput (j : Json) (fuel : ℕ) : Except String Json := do
  let values ← (←j.getObjValAs? (Array Json) "values").mapM (decodeCode fuel)
  let pairs ← j.getObjValAs? (Array (Nat × Nat)) "pairs"
  if pairs.any (fun (i,k)=>decide (values.size ≤ i) || decide (values.size ≤ k)) then
    throw "pair index outside the supplied codes"
  let core := values.map Code.core
  let caps := values.map Code.reach
  return Json.mkObj [
    ("core",toJson core),
    ("caps",toJson (caps.map encodeMaybe)),
    ("spans",toJson (values.map (encodeMaybe ∘ Code.span))),
    ("powers",toJson (values.map (encodeCode ∘ Code.omegaPow))),
    ("pairs",toJson (pairs.map fun (i,k)=>
      let x := (values[i]?).getD Code.zero
      let y := (values[k]?).getD Code.zero
      Json.mkObj [
        ("lt",toJson (x.cmp y == Ordering.lt)),
        ("sum",encodeCode (x.plus y)),
        ("row",toJson (cachedRowOne x y ((core[k]?).getD false) ((caps[i]?).getD none)))]))]

def main : IO Unit := do
  let s ← (←IO.getStdin).readToEnd
  match Json.parse s >>= fun j=>runInput j (s.length+1) with
  | .ok r => IO.println r.compress
  | .error m => throw (IO.userError m)
