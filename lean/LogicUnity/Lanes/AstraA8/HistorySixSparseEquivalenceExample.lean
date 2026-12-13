import LogicUnity.Lanes.AstraA8.HistorySixSparseEquivalence
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)

def compressedSixMap (x : ℕ) : ℕ := if x=4 then 3 else x

theorem compressedSixMove : SparseMove [4] 6 [nodeRow 4 6] compressedSixMap := by
  have threeAbsent : ¬Names [4] 6 [nodeRow 4 6] 3 := by unfold Names;decide
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro x low
    simp [compressedSixMap,show x≠4 by omega]
  · intro d
    simp [compressedSixMap,show 6+d≠4 by omega]
  · intro x y nx ny lt
    unfold compressedSixMap
    split_ifs with a b b
    · omega
    · omega
    · have nz : x≠3 := fun hx=>threeAbsent (hx ▸ nx)
      omega
    exact lt

def stretchedSix : ℕ→ℕ := stretchArchive 6 6

/-- This literal sparse rename truly compresses:
source name 4 goes to 3, with 2 fixed. No total
extension exists at the original cut. Canonical
roots permit a total test in a rank-equivalent
width-six world, with the cut moving from 6 to 26. -/
theorem genuine_compression_has_equivalent_total_test :
    (¬∃ h,Move 6 h ∧ ∀ x,Names [4] 6 [nodeRow 4 6] x → h x=compressedSixMap x) ∧
    (∃ h,Move 6 h ∧ h 4=8 ∧ h 6=26) ∧
    Six (rootRealization stretchedSix P₅++[nodeRow 8 26]) ∧
    (A (rootRealization stretchedSix P₅++[nodeRow 8 26]) ↔ A (P₅++[nodeRow 3 6])) := by
  have ⟨gMove,h,hm,matchNames⟩ := compressedSixMove.dilates
  have gProof : Move (P₅.length+1) stretchedSix := gMove
  have ok : Six (P₅++[nodeRow 3 6]) := ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  have v : Unbounded.Tape (P₅++[nodeRow 3 6]) := ⟨ok.1,ok.2.1⟩
  have row : ([nodeRow 3 6] : Pat).map (mapRow stretchedSix)=[nodeRow 8 26] := by decide
  obtain ⟨shadow,roots,pad⟩ := rootRealization_append gProof v (by decide)
  have six := rootRealization_append_six gProof ok (by decide)
  rw [row] at shadow roots pad six
  refine ⟨?_,⟨h,hm,?_,?_⟩,six,
    root_padded_rank_iff ⟨_,_,stretchedSix,shadow,v,pad⟩ roots⟩
  · rintro ⟨j,move,agree⟩
    have bound : 4≤j 4 := move.mono.id_le _
    have atFour := agree 4 (.inr (.inl (by decide)))
    change j 4=3 at atFour
    omega
  · exact (matchNames 4 (.inr (.inl (by decide)))).trans (by decide)
  · exact (matchNames 6 (.inr (.inr (.inl le_rfl)))).trans (by decide)

#print axioms genuine_compression_has_equivalent_total_test
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
