import LogicUnity.CrossRepo.PointerCoverParseCompare

/-!
# Checks on the literal comparator, including a raised position and crossing links
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
variable {s v : Events} {e : Event} {kids : Fin d → Mixed} {xs : List ℕ}
variable {B D : Pat} {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}

/-- Two children, then the two crossing links, then a link to a link
and another link to the first child. -/
def crossed : Mixed := .move g2raise .seed 1 (fun _ => .seed) [0,0,1,2,3,1]

theorem legal_crossed : crossed.legal := (Mixed.ok_iff _).mp (by decide)
theorem legal_g2eq : g2eq.legal := (Mixed.ok_iff _).mp (by decide)

theorem compare_crossed (g : Jumps T F) :
    compareTapes (T 5) (T 5) (crossed.tape T) (g2eq.tape T) = some .gt := by
  rw [compare_recovery g g legal_crossed legal_g2eq]
  decide

/-- The empty child dictionary makes the first letter of g1b an
unavailable back reference. A syntactic grade comparison alone could
not detect this. -/
theorem first_link_illegal : ¬ g1b.legal := by
  rw [← Mixed.ok_iff]
  decide

private def run (p : Mixed) := p.tape epsStep

-- Concrete evaluator regression checks. The correctness theorems above
-- and in the imported modules do not use evaluation as evidence.
#guard (run crossed).length == 158
#guard compareQi (run g1a) (run g2raise) == some .lt
#guard compareQi (run g1eq1) (run g1eq2) == some .eq
#guard compareQi (run g2raise) (run g2eq) == some .eq
#guard compareQi (run g1b) (run g1a) == none
#guard compareQi (run crossed) (run g2eq) == some .gt
#guard compareQi (run crossed) (run crossed) == some .eq
#guard compareQi (run crossed) (run crossed ++ [([],0)]) == none

#print axioms legal_crossed
#print axioms compare_crossed
#print axioms first_link_illegal

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
