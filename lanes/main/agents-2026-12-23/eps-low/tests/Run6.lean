import RoadCrossRootEpsLowNames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary LogicUnity.CrossRepo.DotCrossRootIterEpsDigits LogicUnity.CrossRepo.DotCrossRootIterEpsCompile LogicUnity.CrossRepo.DotCrossRootGapEmit
def nm (U : Pat) : Option CutAddr := endpointQ (tapeFuel (stem++U).length) (stem++U)
def dec (U : Pat) : Bool := (nm U).isSome
def z2 : Pat := rootZero ++ [([3,4,5,7,8],2)]
def adv (U : Pat) := U ++ epsStep (slot U)
def cmpU (U V : Pat) : Option Ordering := do cmpE epsStep (← nm U) (← nm V)
def T2 (j : ℕ) : Pat := [([3,4,j,j+1],1),([3,4,j,j+1,j+2],2),([3,4,j,j+2,j+3],2)]
def zs : ℕ → Pat | 0 => z2 | n+1 => zs n ++ T2 (slot (zs n))
def lz (n : ℕ) : Pat := Product.sequence z2 (feed2 (slot z2)) n
def call (U : Pat) (n : ℕ) : Option Pat := (RawCallOrder.rawStep (stem++U) n).map (·.drop 3)
def z3 : Pat := z2 ++ [([3,4,5,8,9],2)]
#eval (List.range 3).map fun n => (List.range 9).filter fun m => call z2 n == some (lib m)
#eval (List.range 3).map fun n => (List.range 9).filter fun m => call (zs 1) n == some (lz m)
#eval (cmpU (lz 1) (adv z2), cmpU z2 zetaTape, (call (adv z2) 0).map (dec ·))
#eval call z3 0
#eval call z3 1
#eval (List.range 3).map fun n => (List.range 9).filter fun m => call z3 n == some (zs m)
def next (P : Pat) : List Pat := ((List.range (P.length+1)).drop 7).flatMap fun k => ([0,1].filterMap fun n => RawCallOrder.rawStep (P.take k) n) ++ [P.take k]
def rounds : ℕ → List Pat → List Pat
  | 0,l => l
  | n+1,l => rounds n ((l ++ l.flatMap next).filter (fun P => P.length ≤ 16 ∧ 3 < P.length)).dedup
def cand : List Pat := (((rounds 6 [stem++z3]).map (·.drop 3)).filter fun U => U.all formOK && dec (Product.advance U)).filter fun U => cmpU (zs 2) U == some Ordering.lt && cmpU U z3 == some Ordering.lt
def srt : List Pat := cand.mergeSort fun U V => cmpU U V != some Ordering.gt
#eval srt.length
#eval (do for U in srt.take 25 do IO.println s!"{U.drop 4} | vs z_4: {repr (cmpU U (zs 4))}" : IO Unit)
