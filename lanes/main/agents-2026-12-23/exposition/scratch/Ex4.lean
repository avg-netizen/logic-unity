import LogicUnity.CrossRepo.RoadCrossRootMain
import LogicUnity.CrossRepo.RoadCrossRootOpsArith
-- Sum, product and power of the tape C, as terms of the joint class: number of rows, whether the rank occurs in the class, the tape
open LogicUnity LogicUnity.TrackA LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
def c : Te Ix := .ep ⟨pureD .seed,pureD_ok ⟨trivial,trivial,trivial⟩⟩ .z
def om : Te Ix := .pw (.pw .z .z) .z
def e0 : Te Ix := .ep ⟨.low 0,trivial⟩ .z
def sho (r : Raw.Row × ℕ) : String := "(" ++ ",".intercalate (r.1.map toString) ++ ")" ++ (if r.1.length % 2 = 0 ∧ r.1.length ≠ 4 then s!"/{r.2}" else "")
def tell (n : String) (t : Te Ix) : IO Unit := do
  let P := tapeZ t
  IO.println s!"{n}: {P.length} rows, rank in the joint class: {inzB t}\n  {String.join (P.map sho)}"
#eval tell "C" c
#eval tell "C*w" (Te.mulT c om)
#eval tell "C*C" (Te.mulT c c)
#eval tell "w*C" (Te.mulT om c)
#eval tell "C^w" (Te.opowT c om)
#eval tell "w^C" (Te.opowT om c)
#eval tell "e0*e0" (Te.mulT e0 e0)
#eval tell "e0+C" (Te.add e0 c)
#eval tell "C+e0" (Te.add c e0)
