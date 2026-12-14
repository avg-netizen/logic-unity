import LogicUnity.CrossRepo.DeepItemsRank
import LogicUnity.CrossRepo.ForeignSecondCopy

/-! The exact rank of the second whole copy (note A-R980).

After its four M calls (`ForeignSecondCopy.opening`) the tape of two pairs is the row
word of a term of `DeepItems`: a unit over the first pair whose marker body is a copy
head with one node under the head, and the children of that node are a pair. So
`DeepItems.Term.rank` gives its rank exactly, where A-R977 had a lower bound from an
eleven-row prefix. -/
namespace LogicUnity.CrossRepo.DeepSecondCopy

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo DeepItems DeepStem
open scoped Ordinal

/-- A marker body over the first pair, under the two root nodes. -/
def wrap (b : DeepItems.Body) : DeepItems.Roots :=
  .node .nil (.node .nil (.unit .omega (.mark .nil b)))

/-- The second whole copy after its four M calls. -/
def second : DeepItems.Roots := wrap (.copy .nil (.node .nil .omega))

set_option maxRecDepth 4096 in
theorem second_rows : second.rows = ForeignSecondCopy.afterFour := by decide

/-- The eleven-row prefix of A-R977 is the same term without the children of the node. -/
theorem prefix_rows :
    (wrap (.copy .nil (.node .nil .nil))).rows = ForeignSecondCopy.limit := by decide

theorem wrap_value (b : DeepItems.Body) :
    (wrap b).eval.val = ω^ω^(b.eval.act (action 0) smallVeblenOrdinal) := by
  simp [wrap,DeepItems.Term.eval]

/-- The tape of two pairs has exactly the rank of the term. -/
theorem twoCopies_rank :
    HasRankRaw ForeignSecondCopy.twoCopies second.eval.val :=
  rank_of_moves ForeignSecondCopy.opening (second_rows ▸ second.rank)

/-- The value: the copy head carries a node of value `ω^S`, over the empty body, and
the marker acts at the value `S` of the first pair. -/
theorem second_value :
    second.eval.val =
      ω^ω^(deepStem (ω^smallVeblenOrdinal) Delta 0 (action 0) smallVeblenOrdinal) := by
  rw [second,wrap_value,DeepItems.Term.copy_act]
  simp only [DeepItems.Term.eval,zero_add]

#print axioms twoCopies_rank
#print axioms second_value
end LogicUnity.CrossRepo.DeepSecondCopy
