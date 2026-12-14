import LogicUnity.CrossRepo.ParamChildBlock

/-!
The second literal whole copy of the empty parameterized child block exposes
an eleven-row limit prefix after four actual M calls. Its expansion retains
the first foreign Items block and runs an arbitrary dyadic marker family.
The finite opening is checked by kernel reduction; the expansion and rank
transport are uniform in the expansion parameter.
-/
namespace LogicUnity.CrossRepo.ForeignSecondCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3
open LogicUnity.CrossRepo RawBLPWellFormed RawStableCopy RawStableFrontier
open BOGainLimit BOGainMultiplication

/-- Both whole copies retain the shared row-three and row-four owners. -/
def twoCopies : Pat :=
  stem4 ++ RawTransientClosure.copies 5 (ParamChildBlock.body (.nil : Roots)) 2

/-- The first foreign Items block is retained before the second unit and marker. -/
def stem : Pat := compact 1 ++ [([3,4,8,9],1),([3,4,8,9,10],2)]

def approximant (d : ℕ) : Pat := stem ++ CopyChild.heads [3,4,8,9] 3 10 d

def limit : Pat := approximant 1 ++ [nodeRow 10 11]

/-- The captured three-row tail remains after the prefix has become visible. -/
def afterFour : Pat := limit ++
  [([10,11,12,13],1),([10,11,12,13,14],2),([12,13,14,15],1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem opening : moves 4 twoCopies = some afterFour := by decide

theorem limit_prefix : limit <+: afterFour := List.prefix_append ..

theorem limit_length : limit.length = 11 := by decide

theorem limit_valid : Valid limit := valid_iff_syntax.mpr (by decide)

theorem limit_stable : Stable limit := stable_of_local (by decide)

theorem limit_case : Raw.case limit = .limit := by decide

/-- Every child retains the incoming foreign block and second unit/marker stem;
    only the number of copy heads varies with the expansion parameter. -/
theorem limit_E (m : ℕ) : E limit m = some (approximant (2^m)) := by
  rw [limit,E_concat,fromEnd_nodeRow (by decide : (10 : ℕ) ≠ 0)]
  change Eiter 10 m (stem ++ CopyChild.heads [3,4,8,9] 3 10 1) =
    some (stem ++ CopyChild.heads [3,4,8,9] 3 10 (2^m))
  rw [CopyChild.iter_heads
    (pre := stem) (by decide : stem.length+1=10) (by decide : 3≤10)
    (by decide : ∀ x ∈ ([3,4,8,9] : Row), x<10) m 1,one_mul]

theorem limit_below_twoCopies : Below limit twoCopies :=
  Below.comp (below_prefix limit_stable (by rw [limit_length]; decide) limit_prefix)
    (below_moves opening)

theorem twoCopies_expansion :
    E (BOReactivatedBridge.p5 (ParamChildBlock.body (.nil : Roots))) 1 =
      some twoCopies := by decide

theorem pointer_case :
    Raw.case (BOReactivatedBridge.p5 (ParamChildBlock.body (.nil : Roots))) = .limit :=
  by decide

theorem limit_below_p5 :
    Below limit (BOReactivatedBridge.p5 (ParamChildBlock.body (.nil : Roots))) :=
  Below.comp limit_below_twoCopies (below_E 0 pointer_case twoCopies_expansion)

theorem limit_below_compact : Below limit (compact 2) := by
  have e : BOReactivatedBridge.p5 (ParamChildBlock.body (.nil : Roots)) = part 1 5 :=
    by decide
  have b : Below limit (part 1 5) := by rw [←e]; exact limit_below_p5
  intro α rank
  exact Below.comp b (below_fifth 1) rank

end LogicUnity.CrossRepo.ForeignSecondCopy

#print axioms LogicUnity.CrossRepo.ForeignSecondCopy.opening
#print axioms LogicUnity.CrossRepo.ForeignSecondCopy.limit_E
#print axioms LogicUnity.CrossRepo.ForeignSecondCopy.limit_below_compact
