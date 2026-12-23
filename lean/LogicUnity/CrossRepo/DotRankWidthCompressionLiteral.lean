import LogicUnity.CrossRepo.DotRankWidthCompressionExternal
import LogicUnity.CrossRepo.RawStableCopy
import LogicUnity.CrossRepo.BOPathProductRows

namespace LogicUnity.CrossRepo.DotRankWidthCompressionLiteral
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open LogicUnity.Lanes.AstraA2
open BOPath.Above.Product
open DotRankWidthCompressionExternal

def preTape : Pat := stem ++ [
  ([0,1,2,3,4,5],3), ([3,4,5,6],1),
  ([3,4,5,6,7],2), ([0,1,2,6,7,8],3),
  ([0,1,2,7,8,9],3)]

def input : Pat := preTape++[wide]
def child : Pat := preTape++[([6,7,8,9,10],2)]

theorem valid_input : Valid input := valid_iff_syntax.mpr (by decide)
theorem stable_input : Stable input := stable_of_local (by decide)
theorem valid_child : Valid child := valid_iff_syntax.mpr (by decide)
theorem stable_child : Stable child := stable_of_local (by decide)
theorem actual_move : case input = .M ∧ copied input = some child ∧ M input = some child := by decide

theorem no_external_direct_replay :
    optMap (apEntry wide.1 wide.2) [3,4,5] = some [6,7,8] ∧
      ¬ ExternalPath 6 [3,4,5] [6,7,8] :=
  ⟨wide_move,no_external_factorization⟩

#print axioms valid_input
#print axioms stable_input
#print axioms actual_move
#print axioms no_external_direct_replay
end LogicUnity.CrossRepo.DotRankWidthCompressionLiteral
