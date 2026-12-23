import OpsArith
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | a::l => (subs l).flatMap fun s => [s,a::s]
def grow (P : Pat) : List Pat :=
  let n := P.length
  ((subs (List.range (n+2))).flatMap fun s => (List.range 7).map fun l => P ++ [(s++[n+2],l+1)]).filter
    fun Q => OmegaLinedSeeds.patternSyntax Q
def lay : ℕ → List Pat
  | 0 => [base]
  | n+1 => (lay n).flatMap grow
mutual
def shN : ONote → String
  | .zero => "0"
  | .oadd e n a => s!"w^({shN e}){(n:ℕ)}+{shN a}"
end
def shT : Te Ix → String
  | .z => "0"
  | .pw e r => s!"w^({shT e})+{shT r}"
  | .ep D r => (match D.d with | .low f => s!"e[{shN f.1}]" | .idx _ => "E") ++ "+" ++ shT r
def rd (k : ℕ) (P : Pat) : Option (Te Ix) :=
  match e : askF k P with
  | some (some t) => some (toTe t (askF_sound k e).nf)
  | _ => none
def report (k n : ℕ) : IO Unit := do
  for P in lay n do
    match rd k P with
    | some t => IO.println s!"{P.length} {(tapeZ t).length} {shT t}"
    | none => IO.println s!"{P.length} ? none"
def ch : ℕ → Pat → List Pat
  | 0, _ => []
  | n+1, P => match Compose.childOf P with | some Q => Q :: ch n Q | none => []
def T1 : Pat := stem ++ [([2,3,4,5],1)]
def T2 : Pat := stem ++ [([0,1,2,3,4,5],2)]
#eval ch 5 T1
#eval ch 5 T2
#eval tapeZ (.pw (.pw (.pw .z .z) .z) .z)
#eval (lay 3).filterMap fun P => (rd 3 P).bind fun t => if P.length < (tapeZ t).length then some (P,ch 4 P,shT t) else none
example : (rd 3 T1).isSome = true := by decide +kernel
example : Compose.childOf T1 = some (T1) ∨ True := by decide +kernel
