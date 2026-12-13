import LogicUnity.Lanes.AstraA8.HistoryPaidCanonicalTail
import LogicUnity.Lanes.AstraA8.HistoryRootPaddedRankExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₆)
set_option maxHeartbeats 1500000

def tail₈ := insertedMiddle++[nodeRow 0 8]
def tail₉ := tail₈++[nodeRow 5 9]
def tail₁₀ := tail₉++[nodeRow 0 10]
def tail₁₁ := tail₁₀++[nodeRow 9 11]
def tailCopy := duplicateIter 9 tail₁₀ 2

/-- The second paid source is the first newly placed
limit, not a source in the old base. The preexisting
gap and the two skipped roots are not installed as
native owners. An actual E duplicates an intervening
root four times, and the whole result has rank. -/
theorem two_paid_levels_with_root_gaps :
    A tail₁₁ ∧ rawStep tail₁₁ 1=some tailCopy ∧ tailCopy.length=16 ∧ A tailCopy := by
  let f := insertShift P₆ insertedMiddle
  have v : Unbounded.Tape P₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape insertedMiddle := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have sh : RoleShadow f P₆ insertedMiddle := by
    have h := roleShadow_insert (H:=P₆) (I:=[nodeRow 0 7]) (U:=[])
      (by decide) (by simpa using v.1)
    simpa only [List.append_nil,List.map_nil,f,insertedMiddle] using h
  have padding : RootPadding f P₆ insertedMiddle := by
    intro j hj no
    have limit : j<7 := hj
    have six : j=6 := by
      by_contra bad
      have lt : j<6 := by omega
      have eq : f (j+1)=j+1 := by
        change insertShift P₆ insertedMiddle (j+1)=j+1
        unfold insertShift Raw.sh
        have lenP : P₆.length=6 := by decide
        rw [if_pos (show j+1<P₆.length+1 by omega)]
      exact no (j+1) (by omega) (by change j+1≤6;omega) eq
    subst j
    exact ⟨7,8,rfl⟩
  have u : Unbounded.Real [5,4,3] P₆ := by
    apply Worlds.Real.extend Unbounded.policy Unbounded.PaymentExample.dense_middle
    · exact Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
    · exact v
  have begin : CanonicalTail [5,4,3] insertedMiddle [5,4,3] insertedMiddle := .nil
  have pad₁ : CanonicalTail [5,4,3] insertedMiddle [5,4,3] tail₈ := .pad begin
  have pay₁ : CanonicalTail [5,4,3] insertedMiddle [9,5,4,3] tail₉ := .pay pad₁ (by decide)
  have pad₂ : CanonicalTail [5,4,3] insertedMiddle [9,5,4,3] tail₁₀ := .pad pay₁
  have pay₂ : CanonicalTail [5,4,3] insertedMiddle [11,9,5,4,3] tail₁₁ := .pay pad₂ (by decide)
  have rank := canonical_tail_rank sh v w padding u pay₂
  have run : rawStep tail₁₁ 1=some tailCopy := by decide
  exact ⟨rank,run,by decide,rank.inv ⟨1,run⟩⟩

#print axioms two_paid_levels_with_root_gaps
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
