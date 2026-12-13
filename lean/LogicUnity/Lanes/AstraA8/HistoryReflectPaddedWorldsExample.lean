import LogicUnity.Lanes.AstraA8.HistoryReflectPaddedWorlds
import LogicUnity.Lanes.AstraA8.HistoryRootPaddedWorldsExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₄ P₆)
set_option maxHeartbeats 2000000

/-- Build four receiving saves directly. Reflect the
actual world through the old root gaps and then use a
reflected save to install a new native level. -/
theorem reflect_nested_world_and_reuse_save :
    Unbounded.Real [8,6,4,3] towerTarget ∧
    Unbounded.Real [6,5,4,3] P₆ ∧
    Unbounded.Real [7,6,5,4,3] (P₆++[nodeRow 6 7]) := by
  let B₅ := P₄++[nodeRow 0 5]
  let B₆ := B₅++[nodeRow 3 6]
  let B₇ := B₆++[nodeRow 0 7]
  let B₈ := B₇++[nodeRow 4 8]
  have base := (Worlds.pushed.mp Unbounded.PaymentExample.dense_middle).2.2.2.1
  have u₄ : Unbounded.Real [4,3] P₄ := base
  have v₅ : Unbounded.Tape B₅ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v₆ : Unbounded.Tape B₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v₇ : Unbounded.Tape B₇ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v₈ : Unbounded.Tape B₈ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have vw : Unbounded.Tape towerTarget := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u₅ : Unbounded.Real [4,3] B₅ :=
    Worlds.Real.extend Unbounded.policy u₄
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v₅
  have u₆ : Unbounded.Real [6,4,3] B₆ :=
    Worlds.Real.cons Unbounded.policy u₅ (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v₆
  have u₇ : Unbounded.Real [6,4,3] B₇ :=
    Worlds.Real.extend Unbounded.policy u₆
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v₇
  have u₈ : Unbounded.Real [8,6,4,3] B₈ :=
    Worlds.Real.cons Unbounded.policy u₇ (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v₈
  have u : Unbounded.Real [8,6,4,3] towerTarget := by
    change Unbounded.Real [8,6,4,3] (B₈++[nodeRow 0 9])
    exact Worlds.Real.extend Unbounded.policy u₈
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) vw
  have vP : Unbounded.Tape P₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have native : Unbounded.Real [6,5,4,3] P₆ :=
    (root_padded_worlds_iff tower_shadow tower_padding vP vw (by decide)).mp u
  refine ⟨u,native,?_⟩
  exact Worlds.Real.cons Unbounded.policy native (by decide)
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide))
    (by decide) ⟨valid_iff_syntax.mpr (by decide),by decide⟩

#print axioms reflect_nested_world_and_reuse_save
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
