import LogicUnity.CrossRepo.RoadCrossRootInc

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {U V W B X : Pat} {a b z : O}

#check @upgrade_eq
#check @sec_fix
#check @zr_eps
#check @spend_total
#check @Amount
#check @digits_exist
#check @Fits.emit
#check @Spare.here
#check @pre_fixed
#check @pre_eps
#check @atom_block
#check @Trial.Hits
#print Trial
#print spend
#check @Here.same
#print Amount

/-- The self-position step begins with the upgraded base step. -/
theorem upgrade_move (T : ℕ → Pat) (j : ℕ) : upgrade T j <+: movePosition T j := by
  rw [upgrade_eq]
  unfold movePosition Product.attach atBlock extendBy pairAt
  simp only [List.append_assoc]
  exact (List.prefix_append_right_inj _).mpr ⟨_,rfl⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
