import LogicUnity.Lanes.AstraA8.HistoryRootPaddedWorlds
import LogicUnity.Lanes.AstraA8.HistoryUniformRootBlocksExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₄ P₆)
set_option maxHeartbeats 2000000

def towerG (x : ℕ) : ℕ := if x≤4 then x else if x=5 then 6 else x+2
def towerTarget : Pat := P₄++[nodeRow 0 5,nodeRow 3 6,nodeRow 0 7,nodeRow 4 8,nodeRow 0 9]

private theorem tower_strict : StrictMono towerG := by
  intro x y u
  unfold towerG
  split_ifs <;> omega

private theorem tower_fix {x : ℕ} (l : x≤2) : towerG x=x := by
  unfold towerG
  rw [if_pos (by omega)]

private theorem tower_shadow : RoleShadow towerG P₆ towerTarget := by
  refine ⟨tower_strict,fun _ h=>tower_fix h,?_⟩
  intro j hj
  have small : j<6 := hj
  have cases' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,rfl⟩

private theorem tower_padding : RootPadding towerG P₆ towerTarget := by
  intro j hj no
  have small : j<9 := hj
  have cases' : j<4 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases' with old|rfl|rfl|rfl|rfl|rfl
  · apply False.elim
    refine no (j+1) (by omega) (by change j+1≤6;omega) ?_
    unfold towerG
    rw [if_pos (by omega)]
  · exact ⟨5,6,rfl⟩
  · exact (no 5 (by decide) (by decide) (by decide)).elim
  · exact ⟨7,8,rfl⟩
  · exact (no 6 (by decide) (by decide) (by decide)).elim
  · exact ⟨9,10,rfl⟩

/-- The new archive cuts before owners 6 and 8 each
include a different root gap. Both nested certificate
levels survive, and a later saved node can call either. -/
theorem transport_two_nested_saved_levels :
    Unbounded.Real [8,6,4,3] towerTarget ∧
    Unbounded.Real [10,8,6,4,3] (towerTarget++[nodeRow 8 10]) := by
  have native : Unbounded.Real [6,5,4,3] P₆ := by
    apply Worlds.Real.cons Unbounded.policy Unbounded.PaymentExample.dense_middle
    · decide
    · exact Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
    · decide
    · exact ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have tv : Unbounded.Tape P₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have tw : Unbounded.Tape towerTarget := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u : Unbounded.Real [8,6,4,3] towerTarget :=
    root_padded_worlds tower_shadow tower_padding tv tw native
  refine ⟨u,?_⟩
  exact Worlds.Real.cons Unbounded.policy u (by decide)
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide))
    (by decide) ⟨valid_iff_syntax.mpr (by decide),by decide⟩

#print axioms transport_two_nested_saved_levels
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
