import LogicUnity.CrossRepo.JointPinsProductIndex

/-!
# Every distributivity test internal to the two families

If both left translates exist, only one configuration can create a
new product on the right with an unnamed inner product on the left.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Products
namespace Name
variable {a b c d e f : Name}

def missing (a b c : Name) : Prop := a = .r a.cut ∧ b = .j (a.cut+2) ∧ c = a

instance (a b c : Name) : Decidable (missing a b c) := by unfold missing; infer_instance

set_option maxHeartbeats 1500000 in
theorem partial_ld (x : a.prod b = some d) (y : a.prod c = some e) :
    d.prod e = if missing a b c then some (.r (a.cut+2)) else (b.prod c).bind a.prod := by
  cases a <;> cases b <;> cases c <;>
    simp only [prod] at x y <;> split_ifs at x y <;> cases x <;> cases y
  all_goals simp [prod,missing,cut]
  all_goals try split_ifs
  all_goals first | rfl | omega | simp
  all_goals omega

theorem hidden (h : missing a b c) : b.prod c = none := by
  obtain ⟨x,t,u⟩ := h
  subst b c
  cases a <;> simp [cut,prod] at x ⊢

theorem distribute (x : a.prod b = some d) (y : a.prod c = some e) (z : b.prod c = some f) :
    d.prod e = a.prod f := by
  have u : ¬ missing a b c := by
    intro h
    rw [hidden h] at z
    contradiction
  rw [partial_ld x y,if_neg u,z]
  rfl

theorem gap (x : a.prod b = some d) (y : a.prod c = some e) (z : b.prod c = none) :
    d.prod e = some f ↔ missing a b c ∧ f = .r (a.cut+2) := by
  rw [partial_ld x y,z]
  split <;> rename_i h <;> simp [h,eq_comm]

end Name

end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Name.partial_ld
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Name.hidden
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Name.distribute
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Name.gap
