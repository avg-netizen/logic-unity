import LogicUnity.Lanes.AstraA8.HistoryRootPaddedReverse
import LogicUnity.Lanes.AstraA8.HistoryPaddedFreshExample
import LogicUnity.Lanes.AstraA8.HistoryInvertPaddedCallerExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₆)
set_option maxHeartbeats 1500000

/-- The receiver is built directly as a native dense
saved world, without using the shadow rank transfer.
Erasing its two trailing roots preserves accessibility. -/
theorem erase_two_roots_from_independently_paid_tape : A P₆ ∧ A callerTape := by
  have v : Unbounded.Tape P₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape callerTape := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have p : RoleShadow id P₆ callerTape := by
    refine ⟨fun _ _ a=>a,fun _ _=>rfl,?_⟩
    intro j hj
    have eq : roleRow id P₆[j]=P₆[j] := role_self v.1 (fun _ _=>rfl) hj
    change (j+1)≤callerTape.length ∧ callerTape.getD (j+1-1) ([],0)=_
    simp only [callerTape]
    rw [Nat.add_sub_cancel,List.getD_append _ _ _ _ hj,List.getD_eq_getElem _ _ hj,eq]
    exact ⟨by rw [List.length_append];omega,rfl⟩
  have roots : RootPadding id P₆ callerTape := by
    intro j hj no
    have bound : j<8 := hj
    have tail : 6≤j := by
      by_contra! low
      exact no (j+1) (by omega) (by change j+1≤6;omega) rfl
    rcases show j=6 ∨ j=7 by omega with rfl|rfl
    · exact ⟨7,8,rfl⟩
    exact ⟨8,9,rfl⟩
  have u : Unbounded.Real [5,4,3] P₆ := by
    apply Worlds.Real.extend Unbounded.policy Unbounded.PaymentExample.dense_middle
    · exact Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
    · exact v
  let B := P₆++[nodeRow 0 7]
  have b : Unbounded.Tape B := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have uB : Unbounded.Real [5,4,3] B :=
    Worlds.Real.extend Unbounded.policy u (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) b
  have uQ : Unbounded.Real [5,4,3] callerTape := by
    change Unbounded.Real [5,4,3] (B++[nodeRow 0 8])
    exact Worlds.Real.extend Unbounded.policy uB (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) w
  have q := (Worlds.Real.base uQ).2
  exact ⟨root_padded_reverse_rank ⟨P₆,callerTape,id,p,v,w⟩ roots q,q⟩

#print axioms erase_two_roots_from_independently_paid_tape
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
