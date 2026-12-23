import WqoYrun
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
namespace Wide
mutual
def shA : At → String
  | .sd => "C"
  | .ix c => "e[" ++ shT c ++ "]"
  | .mv i p q c => s!"m{i}(" ++ shA p ++ "," ++ shA q ++ ";" ++ shT c ++ ")"
def shT : Tm → String
  | .z => "0"
  | .pw .z .z => "1"
  | .pw e .z => "w^(" ++ shT e ++ ")"
  | .pw .z r => "1+" ++ shT r
  | .pw e r => "w^(" ++ shT e ++ ")+" ++ shT r
  | .at a .z => shA a
  | .at a r => shA a ++ "+" ++ shT r
end
def sh (t : Option (Te NA)) : String := match t with | none => "none" | some t => shT (back t)
def exs : List (String × Pat) := [("low",stem++(wA (.ix lowT)).rows),("stub",stubP),("wide",wideP),("new0",stem++(newB 0).rows)]
def timed (s : String) (f : Unit → String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  IO.println s!"{s}: {r}"
  let t1 ← IO.monoMsNow
  IO.println s!"    {t1-t0} ms"
  let h ← IO.FS.Handle.mk "/tmp/claude-1002/s/862958720427/scratchpad/x4.txt" .append
  h.putStrLn s!"{s}: {r}  [{t1-t0} ms]"

def got (P : Pat) : Te NA := (valWF 1 P).getD .z
def lo : Te NA := got (stem++(wA (.ix lowT)).rows)
def st : Te NA := got stubP
def wi : Te NA := got wideP
def nw : Te NA := got (stem++(newB 0).rows)
def chk (s : String) (t u v : Te NA) : IO Unit := timed s fun _ =>
  let R := tapeT v
  let v' := valWF 3 R
  s!"{sh (some v)} rows {R.length} read back {decide (v' = some v)} cmp {repr (Te.cmp t v)} {repr (Te.cmp u v)}"
#eval timed "canonical tape lo" fun _ => let R := tapeT lo; s!"{sh (some lo)} rows {R.length} read back {decide (valWF 1 R = some lo)} same tape {decide (runW 1 R = some R)}"
#eval timed "canonical tape st" fun _ => let R := tapeT st; s!"{sh (some st)} rows {R.length} read back {decide (valWF 1 R = some st)} same tape {decide (runW 1 R = some R)}"
#eval timed "canonical tape wi" fun _ => let R := tapeT wi; s!"{sh (some wi)} rows {R.length} read back {decide (valWF 1 R = some wi)} same tape {decide (runW 1 R = some R)}"
#eval timed "canonical tape nw" fun _ => let R := tapeT nw; s!"{sh (some nw)} rows {R.length} read back {decide (valWF 1 R = some nw)} same tape {decide (runW 1 R = some R)}"
#eval IO.println (repr ([lo,st,wi,nw].map fun a => [lo,st,wi,nw].map fun b => Te.cmp a b))
#eval chk "lo+lo" lo lo (Te.add lo lo)
#eval chk "lo*lo" lo lo (Te.mulT lo lo)
#eval chk "lo^lo" lo lo (Te.opowT lo lo)
#eval chk "lo+st" lo st (Te.add lo st)
#eval chk "lo*st" lo st (Te.mulT lo st)
#eval chk "lo^st" lo st (Te.opowT lo st)
#eval chk "st+lo" st lo (Te.add st lo)
#eval chk "st*lo" st lo (Te.mulT st lo)
#eval chk "st^lo" st lo (Te.opowT st lo)
#eval chk "st+st" st st (Te.add st st)
#eval chk "st*st" st st (Te.mulT st st)
#eval chk "st^st" st st (Te.opowT st st)
#eval chk "lo+wi" lo wi (Te.add lo wi)
#eval chk "lo*wi" lo wi (Te.mulT lo wi)
#eval chk "lo^wi" lo wi (Te.opowT lo wi)
#eval chk "st+wi" st wi (Te.add st wi)
#eval chk "st*wi" st wi (Te.mulT st wi)
#eval chk "st^wi" st wi (Te.opowT st wi)
#eval chk "wi+lo" wi lo (Te.add wi lo)
#eval chk "wi*lo" wi lo (Te.mulT wi lo)
#eval chk "wi^lo" wi lo (Te.opowT wi lo)
#eval chk "wi+st" wi st (Te.add wi st)
#eval chk "wi*st" wi st (Te.mulT wi st)
#eval chk "wi^st" wi st (Te.opowT wi st)
#eval chk "wi+wi" wi wi (Te.add wi wi)
#eval chk "wi*wi" wi wi (Te.mulT wi wi)
#eval chk "wi^wi" wi wi (Te.opowT wi wi)
#eval chk "lo+nw" lo nw (Te.add lo nw)
#eval chk "lo*nw" lo nw (Te.mulT lo nw)
#eval chk "lo^nw" lo nw (Te.opowT lo nw)
#eval chk "st+nw" st nw (Te.add st nw)
#eval chk "st*nw" st nw (Te.mulT st nw)
#eval chk "st^nw" st nw (Te.opowT st nw)
#eval chk "wi+nw" wi nw (Te.add wi nw)
#eval chk "wi*nw" wi nw (Te.mulT wi nw)
#eval chk "wi^nw" wi nw (Te.opowT wi nw)
#eval chk "nw+lo" nw lo (Te.add nw lo)
#eval chk "nw*lo" nw lo (Te.mulT nw lo)
#eval chk "nw^lo" nw lo (Te.opowT nw lo)
#eval chk "nw+st" nw st (Te.add nw st)
#eval chk "nw*st" nw st (Te.mulT nw st)
#eval chk "nw^st" nw st (Te.opowT nw st)
#eval chk "nw+wi" nw wi (Te.add nw wi)
#eval chk "nw*wi" nw wi (Te.mulT nw wi)
#eval chk "nw^wi" nw wi (Te.opowT nw wi)
#eval chk "nw+nw" nw nw (Te.add nw nw)
#eval chk "nw*nw" nw nw (Te.mulT nw nw)
#eval chk "nw^nw" nw nw (Te.opowT nw nw)

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
