import LogicUnity.Lanes.AstraA8.HistoryUnboundedReceiptGenerations
import LogicUnity.Lanes.AstraA8.HistoryFreshRelayReservoirExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 3500000

/-- Full old payment can be carried out even when the
number of real width-six relay donors is unbounded.
The due list is exactly the one new root address,
not one receipt per matching donor. -/
theorem full_payment_for_unbounded_relay_reservoir (n : ℕ) :
    let W := reservoirArchive n
    let q := reservoirCaller n
    let plan := Unbounded.Due reservoirSaves q W.length
    plan=[10+n] ∧ Worlds.Plan Unbounded.Tape W reservoirSaves plan ∧
      Unbounded.Real (Unbounded.Paid reservoirSaves q W.length) W := by
  intro W q plan
  have len : W.length=10+n := by
    change (relayReservoir n++[_]).length=10+n
    simp only [List.length_append,List.length_singleton,relayReservoir_length]
    omega
  have fresh : 10+n∉reservoirSaves := by
    simp only [reservoirSaves,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have eq : plan=[10+n] := by
    let good : ℕ→Bool := fun x=>decide (3≤x ∧ x≤W.length ∧ x∉reservoirSaves)
    change [3,5,7,10+n,11+n,12+n].filter good=[10+n]
    have g3 : good 3=false := by simp [good,reservoirSaves]
    have g5 : good 5=false := by simp [good,reservoirSaves]
    have g7 : good 7=false := by simp [good,reservoirSaves]
    have yes : good (10+n)=true := by
      unfold good
      exact decide_eq_true ⟨by omega,by omega,fresh⟩
    have no₁ : good (11+n)=false := by
      unfold good
      exact decide_eq_false (by omega : ¬(3≤11+n ∧ 11+n≤W.length ∧ 11+n∉reservoirSaves))
    have no₂ : good (12+n)=false := by
      unfold good
      exact decide_eq_false (by omega : ¬(3≤12+n ∧ 12+n≤W.length ∧ 12+n∉reservoirSaves))
    simp only [List.filter_cons,List.filter_nil,g3,g5,g7,yes,no₁,no₂,Bool.false_eq_true,
      if_false,if_true]
  have real : Unbounded.Real ((10+n)::reservoirSaves) W := (reservoirArchive_real n).2
  have suffix := (Worlds.pushed.mp real).2.2.2.2
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    exact ⟨suffix,trivial⟩
  change Unbounded.Real (plan.reverse++reservoirSaves) W
  rw [eq,List.reverse_singleton,List.singleton_append]
  exact real

#print axioms full_payment_for_unbounded_relay_reservoir
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
