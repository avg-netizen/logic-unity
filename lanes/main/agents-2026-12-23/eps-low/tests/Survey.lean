import RoadCrossRootEpsLowNames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary
/-- cone test with the bound of the decision theorem `pathK` -/
def dec (U : Pat) : Bool := (endpointQ (tapeFuel (stem++U).length) (stem++U)).isSome
def nm (U : Pat) : Option CutAddr := endpointQ (tapeFuel (stem++U).length) (stem++U)
#eval tapeFuel 10
#eval (dec zetaTape, dec (Calc.ready zetaTape), dec (Product.advance zetaTape))
/-- one round: all prefixes and their calls 0,1 -/
def next (P : Pat) : List Pat := ((List.range (P.length+1)).drop 4).flatMap fun k => ([0,1].filterMap fun n => RawCallOrder.rawStep (P.take k) n) ++ [P.take k]
def rounds : ℕ → List Pat → List Pat
  | 0,l => l
  | n+1,l => rounds n ((l ++ l.flatMap next).filter (fun P => P.length ≤ 13 ∧ 3 < P.length)).dedup
def all : List Pat := ((rounds 5 [stem++factorRows]).map (·.drop 3)).filter fun U => U.all formOK
def cmpU (U V : Pat) : Option Ordering := do cmpE epsStep (← nm U) (← nm V)
#eval all.length
def up : List Pat := all.filter fun U => cmpU U zetaTape != some .lt
#eval up.length
/-- between ζ₀ and C, sorted by rank: the tape, and whether its ε-jump is in the cone -/
def srt : List Pat := up.mergeSort fun U V => cmpU U V != some .gt
#eval srt.length
def main' : IO Unit := do
  let mut prev : Option Pat := none
  for U in srt do
    let e := match prev with | none => "first" | some V => (if cmpU V U == some Ordering.eq then "=" else "<")
    IO.println s!"{e} jump:{dec (Product.advance U)} ready:{dec (Calc.ready U)} vsC:{repr (cmpU U factorRows)} {U}"
    prev := some U
#eval main'
