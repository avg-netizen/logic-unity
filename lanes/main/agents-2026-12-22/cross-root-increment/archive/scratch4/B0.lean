import LogicUnity.CrossRepo.RoadCrossRootIncInner
import LogicUnity.CrossRepo.NormalizedCoverings
import LogicUnity.CrossRepo.RawStablePrefixAccess
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawStablePrefixAccess RawPersistentPrefix
#check @LogicUnity.CrossRepo.NormalizedCoverings.E_prefix
#check @protected_fold_prefix
#check @copied_preserves
#check @raw_call_valid
#check @Valid.prefix
#check @Valid.dropLast
#print Increasing
#check @RowAt.entry_le
#check @RowAt.step_fits
#check @List.sublist_of_subperm_of_sorted
#check @List.subperm_of_subset
#check @valid_iff_syntax
#print rawStep
def sevenRows : List (Row × ℕ) := [([0,3,4],1),([1,3,4],1),([2,3,4],1),([0,1,3,4],1),([0,2,3,4],1),([1,2,3,4],1),([0,1,2,3,4],2)]
example : ∀ t ∈ ([0,1,2,3,4] : List ℕ).sublists, ∀ l ∈ List.range 4,
    OmegaLinedSeeds.patternSyntax (base ++ [(t,l)]) = true → (t,l) ∈ sevenRows := by decide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
