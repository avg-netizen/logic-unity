import WqoNormalEx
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
#print axioms subL_eq
#print axioms embF_iff
#print axioms emb_iff
#print axioms formLe_refl
#print axioms formLe_trans
#print axioms formLe_wqo
#print axioms covF_iff
#print axioms covF_covT
#print axioms covF_refl_iff
#print axioms covF_trans
#print axioms covF_antisymm
#print axioms covF_rank
#print axioms covF_wqo
#print axioms top_three
#print axioms top_letter
#print axioms top_leaf
#print axioms work_three
#print axioms covF_strict
#print axioms covF_keeps
#print axioms form_not_ranks
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
