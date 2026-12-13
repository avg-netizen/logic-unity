import LogicUnity.Lanes.AstraA8.HistoryReflectPaddedBlock
import LogicUnity.Lanes.AstraA8.HistoryUniformRootBlocksExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₃)
set_option maxHeartbeats 1800000

def reflectedArchive : Pat := P₃++[nodeRow 0 4,nodeRow 0 5]
def reflectedNative : Pat := [nodeRow 3 4]
def reflectedActual : Pat := [nodeRow 3 6,nodeRow 0 7]
def reflectedMap := insertShift P₃ reflectedArchive

/-- The receiving certificate begins at address 6.
The reflected test begins at 4, so it cannot simply
reuse a move at the original receiving archive length.
The kernel proof uses the two-row root buffer. -/
theorem reflect_block_to_shorter_archive :
    Worlds.Block Unbounded.Tape [3] 6 reflectedActual ∧
    Worlds.Block Unbounded.Tape [3] 4 reflectedNative ∧
    A (P₃++reflectedNative) := by
  have v : Unbounded.Tape (P₃++reflectedNative) :=
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape (reflectedArchive++reflectedActual) :=
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have sh : RoleShadow reflectedMap (P₃++reflectedNative) (reflectedArchive++reflectedActual) := by
    have start := roleShadow_insert (H:=P₃) (I:=[nodeRow 0 4,nodeRow 0 5]) (U:=reflectedNative)
      (by decide) v.1
    refine ⟨start.mono,start.fix,?_⟩
    intro j hj
    have few : j<4 := hj
    rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;> exact ⟨by decide,rfl⟩
  have p : RootPadding reflectedMap (P₃++reflectedNative) (reflectedArchive++reflectedActual) := by
    intro j hj no
    have few : j<7 := hj
    have notbase : 3≤j := by
      by_contra! low
      refine no (j+1) (by omega) (by change j+1≤4;omega) ?_
      unfold reflectedMap insertShift Raw.sh
      have e : P₃.length=3 := by decide
      rw [if_pos (by omega)]
    rcases show j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega with rfl|rfl|rfl|rfl
    · exact ⟨4,5,rfl⟩
    · exact ⟨5,6,rfl⟩
    · exact (no 4 (by decide) (by decide) (by decide)).elim
    exact ⟨7,8,rfl⟩
  have b1 : Worlds.Block Unbounded.Tape [3] 6 [nodeRow 3 6] :=
    Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have b2 : Worlds.Block Unbounded.Tape [6,3] 7 [nodeRow 0 7] :=
    Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have b : Worlds.Block Unbounded.Tape [3] 6 reflectedActual :=
    Worlds.Block.join Unbounded.policy (Worlds.persistent Unbounded.policy _) b1 (by decide) b2 (by decide)
  have c : Worlds.Block Unbounded.Tape [3] 4 reflectedNative :=
    root_shadow_block_reflect sh (by decide) v w (by decide) p (by decide) b
  have base₀ : Unbounded.Real [] base :=
    ⟨by decide,(ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩⟩
  have u : Unbounded.Real [3] P₃ :=
    Worlds.Real.cons Unbounded.policy base₀ (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide))
      (by decide) ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  exact ⟨b,c,c.get rfl u (by decide) v⟩

#print axioms reflect_block_to_shorter_archive
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
