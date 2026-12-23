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
#eval (lay 3).length
#eval (lay 2).filterMap fun P => (rd 5 P).bind fun t => if P.length < (tapeZ t).length then some (P,tapeZ t,Raw.case P == .M) else none
#eval show IO Unit from do
  let mut best : Std.HashMap String (ℕ × ℕ × ℕ) := {}
  for P in lay 3 do
    match rd 3 P with
    | some t => do
      let q := shT t
      let (m,c,k) := best.getD q (99,(tapeZ t).length,0)
      best := best.insert q (min m P.length,c,k+1)
    | none => pure ()
  for (q,m,c,k) in best.toList do IO.println s!"{m} {c} count {k}: {q}"
