import LogicUnity.Lanes.AstraA8.HistoryInteriorRootFence
import LogicUnity.Lanes.AstraA8.HistoryUnboundedPayment

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₄)
set_option maxHeartbeats 1500000

def tightFenceTail : Pat := [nodeRow 3 5,nodeRow 5 6]
def fencedTape := P₄++[nodeRow 0 5,nodeRow 0 6,nodeRow 3 7,nodeRow 7 8]
def passiveFenceTail : Pat := [nodeRow 0 5,([4,5,6,7],1)]

/-- Two new root saves precede an already certified
suffix. Its legitimate dependencies are the saved 3
and its own first new owner. -/
theorem paid_interior_fence_keeps_tight_suffix :
    Worlds.Real Unbounded.Tape [7,6,5,3] fencedTape := by
  have old : Worlds.Real Unbounded.Tape [4,3] P₄ :=
    (Worlds.pushed.mp Unbounded.PaymentExample.dense_middle).2.2.2.1
  have h : Unbounded.Tape P₄ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v : Unbounded.Tape (P₄++tightFenceTail) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have first : Worlds.Block Unbounded.Tape [3] 5 [nodeRow 3 5] :=
    Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have second : Worlds.Block Unbounded.Tape [5,3] 6 [nodeRow 5 6] :=
    Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have cert : Worlds.Block Unbounded.Tape [3] 5 tightFenceTail :=
    Worlds.Block.join Unbounded.policy (Worlds.persistent Unbounded.policy _) first (by decide) second (by decide)
  exact (Worlds.Real.certify_after_interior_root_slots (b:=5) (k:=2)
    old.tail h v (by decide) (by decide) cert (by unfold Tight OnRows;decide) (by decide)).2

/-- The real old name 4 is permitted as a passive
nonsource above old save 3. The first new root fence
makes it an unsaved name below a save. -/
theorem passive_old_name_blocks_any_positive_fence (k : ℕ) (k0 : 0<k) :
    Clear [3] 5 passiveFenceTail ∧
    ¬ Clear (Worlds.rootSlots 4 k++[3]) (5+k) (passiveFenceTail.map (mapRow (Raw.sh 5 k))) := by
  have old : ∀ x∈([3]:List ℕ),x<5 := by intro x m;obtain rfl := List.mem_singleton.mp m;decide
  refine ⟨by unfold Clear;decide,?_⟩
  intro c
  exact (by unfold Tight OnRows;decide : ¬Tight [3] 5 passiveFenceTail)
    ((Worlds.shifted_root_fence_iff old k0).mp c)

#print axioms paid_interior_fence_keeps_tight_suffix
#print axioms passive_old_name_blocks_any_positive_fence
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
