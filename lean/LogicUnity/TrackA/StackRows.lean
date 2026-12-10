import LogicUnity.Lanes.AstraA5.SecondGadget
import LogicUnity.TrackA.BridgeGadget

/-!
# LogicUnity.TrackA.StackRows

The row side of nested gadget stacks (A-R41): the rows of a unit at an empty node whose
limit forest is one marker with `d` bare pending copies, closed by a leaf limit row, have
rank `ω^ω^(Hier (B_d g₀) 1 0)` — the supremum of the finite iterates of the operator
`B_d g₀` from `0` — for every `d`. `d = 1` is the `Γ₀` unit of A-R32, `d = 2` the second
gadget of A-R40 (reading `ϑ(Ω³)`); on the reflection side `d` nested gadgets notate
`ϑ(Ω^(d+1))` (A-R41, oracle).
-/

namespace LogicUnity.TrackA

open Ordinal LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
  LogicUnity.Lanes.AstraA3

/-- One marker with `d` bare pending copies, closed by a leaf limit row. -/
def stackRows (d : ℕ) : Pat := (atUnit .nil .nil (.node (.mark .nil (bare d)) .nil)).rows

theorem raw_stack (d : ℕ) :
    HasRankRaw (stackRows d) (ω ^ ω ^ (Hier (B d (action 0)) 1 0)) := by
  have h := (atUnit .nil .nil (.node (.mark .nil (bare d)) .nil)).rank
  rw [atUnit_val] at h
  change HasRankRaw (stackRows d)
    ((0 : Ordinal.{0}) + ω ^ ω ^ (Hier ((bare d).eval.act (action 0)) (ω ^ (0 : Ordinal.{0})) 0)) at h
  rwa [zero_add, bare_act, opow_zero] at h

/-- `d = 2` is the second gadget. -/
theorem stack_two : ω ^ ω ^ (Hier (B 2 (action 0)) 1 0) = LogicUnity.Lanes.AstraA5.secondOrdinal :=
  hasRankRaw_unique (raw_stack 2) LogicUnity.Lanes.AstraA5.raw_second

/-- `d = 1` is the `Γ₀` unit. -/
theorem stack_one : ω ^ ω ^ (Hier (B 1 (action 0)) 1 0) = (Γ₀ : Ordinal.{0}) := by
  have h := bridge_gadget_gamma0
  have e : pat5 (place5 (gadgetTermSucc 1 [])) = stackRows 1 := by decide
  rw [e] at h
  exact hasRankRaw_unique (raw_stack 1) h

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.raw_stack
#print axioms LogicUnity.TrackA.stack_two
#print axioms LogicUnity.TrackA.stack_one
