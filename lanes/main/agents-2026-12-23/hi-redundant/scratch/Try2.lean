import PureFam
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
#eval (lowS1.step 5).length
#eval (ins1.step 5).length
#eval (topS.step 5).length
#eval (topS.step 11).length
example : ∀ t < 22, 0 < t → ∃ y ∈ ((ins1.step 118).getD t ([],0)).1, 118 ≤ y ∧ y < 118+t := by decide +kernel
example : ∀ t < 22, 0 < t → ∃ y ∈ ((ins1.step 5).getD t ([],0)).1, 5 ≤ y ∧ y < 5+t := by decide +kernel
#eval (ins1.step 118).getLast?
#eval inW.inc (pureD .seed) (topS.key.get!) |>.isSome
#eval (match topS.key with | some k => ((Wd.one lowS1).inc (pureD .seed) k).map List.length | none => none)
#eval (match topS.key with | some k => ((Wd.one ins1).inc (pureD .seed) k).map List.length | none => none)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
