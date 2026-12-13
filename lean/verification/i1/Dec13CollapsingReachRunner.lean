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

def runInput (j : Json) (fuel : ℕ) : Except String Json := do
  let values ← (←j.getObjValAs? (Array Json) "values").mapM (decodeCode fuel)
  let pairs ← j.getObjValAs? (Array (Nat × Nat)) "pairs"
  if pairs.any (fun (i,k)=>decide (values.size ≤ i) || decide (values.size ≤ k)) then
    throw "pair index outside the supplied codes"
  let caps := values.map Code.reach
  return Json.mkObj [
    ("core",toJson (values.map Code.core)),
    ("caps",toJson (caps.map encodeMaybe)),
    ("spans",toJson (values.map (encodeMaybe ∘ Code.span))),
    ("powers",toJson (values.map (encodeCode ∘ Code.omegaPow))),
    ("pairs",toJson (pairs.map fun (i,k)=>
      let x := (values[i]?).getD Code.zero
      let y := (values[k]?).getD Code.zero
      Json.mkObj [
        ("lt",toJson (x.cmp y == Ordering.lt)),
        ("sum",encodeCode (x.plus y)),
        ("row",toJson (x.rowOne y))]))]

def main : IO Unit := do
  let s ← (←IO.getStdin).readToEnd
  match Json.parse s >>= fun j=>runInput j (s.length+1) with
  | .ok r => IO.println r.compress
  | .error m => throw (IO.userError m)
