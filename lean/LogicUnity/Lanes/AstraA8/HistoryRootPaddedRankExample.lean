import LogicUnity.Lanes.AstraA8.HistoryRootPaddedRank
import LogicUnity.Lanes.AstraA8.HistoryShadowLimitExample
import LogicUnity.Lanes.AstraA8.HistoryUnboundedPayment

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₆ P₉)
set_option maxHeartbeats 1500000

/-- An actual E call grows one gap into four. The rank
transfer applies to the entire receiver, not just a
fixed set of copy indices or to the native prefix. -/
theorem four_gap_receiver_ranked :
    A (insertedMiddle++[limitReceiver]) ∧ A fourReceiver ∧ fourReceiver.length=16 := by
  let f := insertShift P₆ insertedMiddle
  let N := P₆++[limitNative]
  let B := insertedMiddle++[limitReceiver]
  have v : Unbounded.Tape N := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape B := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have p : RoleShadow f N B := by
    have k := roleShadow_insert (H:=P₆) (I:=[nodeRow 0 7]) (U:=[limitNative])
      (by decide) v.1
    exact k
  have g : RootPadding f N B := by
    intro j hj no
    have limit : j < 8 := by exact hj
    have six : j≥6 := by
      by_contra! less
      have eq : f (j+1)=j+1 := by
        change insertShift P₆ insertedMiddle (j+1)=j+1
        unfold insertShift Raw.sh
        have lenP : P₆.length=6 := by decide
        rw [if_pos (show j+1<P₆.length+1 by omega)]
      exact no (j+1) (by omega) (by change j+1≤7;omega) eq
    rcases show j=6 ∨ j=7 by omega with rfl|rfl
    · exact ⟨7,8,rfl⟩
    exact (no 7 (by decide) (by decide) (by decide)).elim
  have u : Unbounded.Real [5,4,3] P₆ := by
    apply Worlds.Real.extend Unbounded.policy Unbounded.PaymentExample.dense_middle
    · exact Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
    · exact ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have rN : A N := by
    change A (P₆++[nodeRow 5 7])
    have z := Worlds.Real.extend Unbounded.policy u
      (D:=[nodeRow 5 7])
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v
    exact (Worlds.Real.base z).2
  let x : PaddedState := ⟨N,B,f,p,v,w⟩
  have rank := root_padded_rank x g rN
  have step : StepR rawStep fourReceiver B := ⟨1,actual_limit_repeats_trailing_padding.2.1⟩
  exact ⟨rank,rank.inv step,by decide⟩

#print axioms four_gap_receiver_ranked
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
