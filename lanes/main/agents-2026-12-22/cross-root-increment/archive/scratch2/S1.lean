import LogicUnity.CrossRepo.RoadCrossRootIncIndex
import LogicUnity.CrossRepo.RoadCrossRootIncStep

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
#check @cnfVal_lt_opow_succ
#check @record_hits
#check @write_spec_aux
#check @atRoot_hits
#check @Trial.thenDo
#check @Hits.next
#check @ret_hits
#check @trial_value
#check @nonote_repr_lt_coreBound
#check @cmpExpr_spec
#check @Mixed.Normal.describe_in
#check @Mixed.Normal.form_data
#check @Mixed.Normal.describe_out
#check @head_unique
#check @headVal
#print headVal
#check @stage
#print PointerCover.Stack.stage
#check @ceiling_block
#check @next_at
#check @Src.term
#check @Src.legal
#check @Mixed.Normal.unique
#check @Hits.unique
#print Hits
#check @History.digit
#check @pick_mono
#print smallTrial
#print Line
#check @nameChild_sound
#check @lifted
#check @support
example (F : O → O) : PointerCover.Stack.stage F 0 = F := rfl
example (T : ℕ → Pat) : lifted T 0 = T := rfl
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
