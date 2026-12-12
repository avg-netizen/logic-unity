import LogicUnity.TrackA.OmegaLinedRows
import LogicUnity.CrossRepo.WideCompletionWord
import LogicUnity.Lanes.AstraA.Named

/-! Checks that the literal seeds, not only schematic rows,
satisfy the input conditions of the arithmetic compiler. -/
namespace LogicUnity.CrossRepo.OmegaLinedSeeds

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.TrackA.OmegaLinedRows

def rowSyntax (i : ℕ) (r : Row×ℕ) : Bool :=
  decide (3≤r.1.length) && decide (r.1.Pairwise (·<·)) &&
    decide (fromEnd r.1 2=i ∧ fromEnd r.1 1=i+1) &&
    (if r.1.length%2=1 then r.2 == (r.1.length-1)/2
      else if r.1.length=4 then r.2 == 1
      else r.2 == r.1.length/2 || r.2 == r.1.length/2-1)

def patternSyntax (P : Pat) : Bool :=
  decide (2≤P.length) && P.take 2 == base &&
    (List.range P.length).all (fun i=>rowSyntax (i+1) (P.getD i ([],0)))

theorem wide_syntax : patternSyntax WideCompletionWord.seed=true := by decide

theorem bo_syntax : patternSyntax LogicUnity.Lanes.AstraA.Named.bo=true := by decide
theorem init_syntax : patternSyntax LogicUnity.Lanes.AstraA.Named.init=true := by decide

end LogicUnity.CrossRepo.OmegaLinedSeeds

#print axioms LogicUnity.CrossRepo.OmegaLinedSeeds.wide_syntax
#print axioms LogicUnity.CrossRepo.OmegaLinedSeeds.bo_syntax
#print axioms LogicUnity.CrossRepo.OmegaLinedSeeds.init_syntax
