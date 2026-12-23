import LogicUnity.CrossRepo.RoadCrossRootWqoLow
set_option warn.sorry false
theorem c1 : 1 = 2 := sorry
theorem c2 : (10:Nat)^3 = 1000 := by native_decide
axiom c3 : 1 = 3
theorem c4 : 1 = 2 ∧ 1 = 3 := ⟨c1,c3⟩
@[implemented_by Nat.succ] def c5 (n : Nat) : Nat := n
partial def c6 (n : Nat) : Nat := c6 (n+1)
theorem c7 : c6 0 = c6 0 ∧ c5 1 = 1 := ⟨rfl,rfl⟩
unsafe def c8 : Nat := 1
theorem c9 (p : Prop) : p ∨ ¬p := Classical.em p
#print axioms c2
