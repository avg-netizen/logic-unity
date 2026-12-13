import LogicUnity.Lanes.AstraA8.HistoryBufferedSelfRead
import LogicUnity.Lanes.AstraA8.HistoryUnboundedPayment

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)
set_option maxHeartbeats 2000000

def parked₆ := P₅++[nodeRow 0 6]
def parked₇ := parked₆++[nodeRow 0 7]
def parkedTape := parked₇++[nodeRow 0 8]
def parkingRow : Pat := [nodeRow 0 9]
def parkedQ : R := ([3,5,7,8,9,10],3)
def parkingMap (x : ℕ) := if x≤2 then x else x+5

private theorem parking_ren :
    Ren (cutLo parkedQ-1) (parkedTape++parkingRow).length
      (Worlds.SelfReadNames [4,3] parkedTape parkedQ) parkingMap := by
  have base : cutLo parkedQ-1=4 := by decide
  have full : (parkedTape++parkingRow).length=9 := by decide
  refine ⟨by decide,by decide,fun _ h=>.inl h,?_,fun _ h=>.inr (.inr (.inl (by omega))),?_,?_⟩
  · intro x h;unfold parkingMap;rw [if_pos h]
  · intro x h
    rw [base,full]
    unfold parkingMap
    rw [if_neg (by omega)]
  intro a b _ _ lt
  unfold parkingMap
  split_ifs <;> omega

private theorem park_donor : Unbounded.Real [5,4,3] parkedTape := by
  have v6 : Unbounded.Tape parked₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v7 : Unbounded.Tape parked₇ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v8 : Unbounded.Tape parkedTape := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u6 : Unbounded.Real [5,4,3] parked₆ :=
    Worlds.Real.extend Unbounded.policy Unbounded.PaymentExample.dense_middle
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v6
  have u7 : Unbounded.Real [5,4,3] parked₇ :=
    Worlds.Real.extend Unbounded.policy u6
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v7
  exact Worlds.Real.extend Unbounded.policy u7
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v8

private theorem park_receive : Unbounded.Real [9,8] (parkedTape++parkingRow) := by
  have v6 : Unbounded.Tape parked₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v7 : Unbounded.Tape parked₇ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v8 : Unbounded.Tape parkedTape := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v9 : Unbounded.Tape (parkedTape++parkingRow) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u6 : Unbounded.Real [] parked₆ :=
    Worlds.Real.extend Unbounded.policy Unbounded.PaymentExample.dense_middle.tail.tail.tail
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v6
  have u7 : Unbounded.Real [] parked₇ :=
    Worlds.Real.extend Unbounded.policy u6
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v7
  have u8 : Unbounded.Real [8] parkedTape :=
    Worlds.Real.cons Unbounded.policy u7 (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v8
  exact Worlds.Real.cons Unbounded.policy u8 (by decide)
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v9

/-- Actual step-three Fresh: old save 3 must move to
the very last old address 8. Old save 4 is dormant,
but its required increasing slot would have to be
above 8, impossible in the original context. The
temporary root 9 provides exactly that missing slot.
The real output retains save 8 and does not keep 9. -/
theorem genuine_dormant_slot_repaired :
    History.needsTarget [7,5,4,3] parkedTape parkedQ ∧
    (¬ ∃ f, Ren (cutLo parkedQ-1) parkedTape.length
      (Worlds.SelfReadNames [4,3] parkedTape parkedQ) f ∧ f 3=8) ∧
    Ranked (parkedTape++[parkedQ]) ∧
    Worlds.Real Unbounded.Tape [8] (parkedTape++[nodeRow 8 9,nodeRow 0 10]) := by
  have t : Unbounded.Tape (parkedTape++[parkedQ]) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape (parkedTape++parkingRow) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have buf := Worlds.Real.clean_buffered_self_read
    (Γ:=[4,3]) (W:=parkedTape) (I:=parkingRow) (q:=parkedQ) (f:=parkingMap)
    park_donor park_receive t w (by decide)
    (fits_of_copy t.1 (by decide) (by decide))
    (by intro r m;obtain rfl := List.mem_singleton.mp m;exact ⟨9,10,rfl⟩)
    parking_ren (by decide) (Extra:=[9]) (Δ:=[8]) (by decide) (by decide)
  have fresh : History.needsTarget [7,5,4,3] parkedTape parkedQ :=
    ⟨nodeRow 3 5,by decide,by decide,by decide,by decide⟩
  refine ⟨fresh,?_,buf.1,buf.2.2.1⟩
  rintro ⟨f,move,eq⟩
  have a : Worlds.SelfReadNames [4,3] parkedTape parkedQ 3 := .inr (.inl (by decide))
  have b : Worlds.SelfReadNames [4,3] parkedTape parkedQ 4 := .inr (.inl (by decide))
  have z := move.low b (by decide : 4≤cutLo parkedQ-1)
  have t := move.lt a b (by decide : 3<4)
  rw [eq] at t
  change f 4≤8 at z
  omega

#print axioms genuine_dormant_slot_repaired
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
