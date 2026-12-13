import LogicUnity.Lanes.AstraA8.HistoryParkDormantSaves
import LogicUnity.Lanes.AstraA8.HistoryUnboundedPayment

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₄)
set_option maxHeartbeats 2000000

def twoPark₅ := P₄++[nodeRow 0 5]
def twoPark₆ := twoPark₅++[nodeRow 3 6]
def twoPark₇ := twoPark₆++[nodeRow 0 7]
def twoPark₈ := twoPark₇++[nodeRow 0 8]
def twoParkTape := twoPark₈++[nodeRow 0 9]
def twoParkQ : R := ([3,6,8,9,10,11],3)
def twoParkLive (x : ℕ) := if x=3 then 9 else x

private theorem two_live_names {x : ℕ}
    (m : Worlds.activeOldNames [3] twoParkTape twoParkQ x) (low : x<cutLo twoParkQ) : x≤3 := by
  rcases m with base|paid|⟨t,m,mt⟩
  · omega
  · obtain rfl := List.mem_singleton.mp paid
    decide
  · have e : spanRows twoParkTape twoParkQ=[nodeRow 3 6,nodeRow 0 7] := by decide
    rw [e] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    change x<6 at low
    rcases m with rfl|rfl
    · change x∈[0,1,2,3,6,7] at mt
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
      omega
    · change x∈[0,1,2,7,8] at mt
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
      omega

private theorem two_live_placement : Worlds.ParkingBase [3] twoParkTape twoParkQ twoParkLive := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x sm
    unfold twoParkLive
    rw [if_neg (by omega)]
  · intro x m
    obtain rfl := List.mem_singleton.mp m
    decide
  · intro x m low
    have l := two_live_names m low
    change twoParkLive x≤9
    unfold twoParkLive
    split_ifs <;> omega
  · intro a b ma mb bLow ab
    have x := two_live_names ma (ab.trans bLow)
    have y := two_live_names mb bLow
    unfold twoParkLive
    split_ifs <;> omega
  · intro t mt x m low
    have l := two_live_names (.inr (.inr ⟨t,mt,m⟩)) low
    rcases show x=0 ∨ x=1 ∨ x=2 ∨ x=3 by omega with rfl|rfl|rfl|rfl <;> decide

/-- Neither dormant name 4 or 5 fits after the active
image 9 in the real tape. Both are parked in increasing
order on two arbitrary temporary roots. The real
result retains only save 9. -/
theorem park_two_dormant_saves :
    History.needsTarget [8,6,5,4,3] twoParkTape twoParkQ ∧
    Worlds.placeDormant [5,4] 9 6 twoParkLive 5=11 ∧
    Worlds.placeDormant [5,4] 9 6 twoParkLive 4=10 ∧
    Ranked (twoParkTape++[twoParkQ]) ∧
    Worlds.Real Unbounded.Tape [9] (twoParkTape++[nodeRow 9 10,nodeRow 0 11]) := by
  have v5 : Unbounded.Tape twoPark₅ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v6 : Unbounded.Tape twoPark₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v7 : Unbounded.Tape twoPark₇ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v8 : Unbounded.Tape twoPark₈ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v9 : Unbounded.Tape twoParkTape := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have before := (Worlds.pushed.mp Unbounded.PaymentExample.dense_middle).2.2.2.1
  have u4 : Unbounded.Real [4,3] P₄ := before
  have u5 : Unbounded.Real [5,4,3] twoPark₅ :=
    Worlds.Real.cons Unbounded.policy u4 (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v5
  have u6 : Unbounded.Real [6,5,4,3] twoPark₆ :=
    Worlds.Real.cons Unbounded.policy u5 (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v6
  have u7 : Unbounded.Real [6,5,4,3] twoPark₇ :=
    Worlds.Real.extend Unbounded.policy u6 (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v7
  have u8 : Unbounded.Real [6,5,4,3] twoPark₈ :=
    Worlds.Real.extend Unbounded.policy u7 (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v8
  have u9 : Unbounded.Real [6,5,4,3] twoParkTape :=
    Worlds.Real.extend Unbounded.policy u8 (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v9
  have received : Unbounded.Real [9] twoParkTape :=
    Worlds.Real.cons Unbounded.policy u8.tail.tail.tail.tail (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v9
  have tape : Unbounded.Tape (twoParkTape++[twoParkQ]) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have parked := Worlds.Real.park_dormant_self_read
    (Dorm:=[5,4]) (Λ:=[3]) (W:=twoParkTape) (q:=twoParkQ) (f:=twoParkLive)
    u9 received v9 tape (by decide) (fits_of_copy tape.1 (by decide) (by decide)) two_live_placement
    (by decide) (by decide) (by
      intro z zMem x mx xl
      have bound := two_live_names mx xl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at zMem
      omega)
  exact ⟨⟨nodeRow 3 6,by decide,by decide,by decide,by decide⟩,
    by decide,by decide,parked.1,parked.2.2.1⟩

#print axioms park_two_dormant_saves
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
