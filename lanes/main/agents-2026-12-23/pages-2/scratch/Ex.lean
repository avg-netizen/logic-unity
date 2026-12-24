import LogicUnity.CrossRepo.RoadCrossRootPlainRank
import LogicUnity.CrossRepo.RoadFiniteProofAudOrder
/-! The examples for section 1 and 2 of the Mixed page, computed with the definitions of `RoadCrossRootPlain` (rules, calls) and of the library (tapes of terms). -/
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
namespace Ex
open RoadCrossRoot.Plain
def sr (r : List ℕ × ℕ) : String := "(" ++ ",".intercalate (r.1.map toString) ++ ")/" ++ toString r.2
def st (P : List (List ℕ × ℕ)) : String := " ".intercalate (P.map sr)
def S : Tape := two ++ [([0,1,2,3,4],2)]
def W : Tape := S ++ [([0,1,2,3,4,5],3)]
def Q : Tape := S ++ [([2,3,4,5],1)]
/-- The finite rank of a tape that meets only the rules 1, 2, 3, 5. -/
def fin : ℕ → Tape → Option ℕ
  | 0, _ => none
  | n+1, P => match rule P with
    | 1 => some 0
    | 2 => fin n P.dropLast
    | 3 => (fin n P.dropLast).map (· + 1)
    | 5 => (call P 0).bind (fin n)
    | _ => none
def show1 (P : Tape) : IO Unit := do
  IO.println s!"rule {rule P}: {st P}"
#eval show IO Unit from do
  show1 S; show1 W
  for m in [0:4] do
    match call W m with
    | some P => IO.println s!"  m={m+1}: rank {fin 100 P}"; show1 P
    | none => IO.println "none"
#eval show IO Unit from do
  let mut P := Q
  for _ in [0:4] do
    show1 P
    match copy P with
    | some C => IO.println s!"    copied: {st C}"
    | none => pure ()
    P := (call P 0).getD []
def mv (p q : Mixed) (ks : List Mixed) (w : List ℕ) : Mixed := .move p q ks.length (fun i => ks[i]) w
#eval show IO Unit from do
  for p in [Mixed.seed, mv .seed .seed [] [], mv .seed .seed [.seed] [0], .raise .seed] do
    let U := p.tape epsStep
    IO.println s!"{U.length} rows, ok {Mixed.ok p}, canonical {decide (Mixed.Normal.standard (epsStep 5) U)}: {st U}"
end Ex
