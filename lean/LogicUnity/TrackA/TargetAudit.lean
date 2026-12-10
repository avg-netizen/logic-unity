import LogicUnity.TrackA.Targets

/-!
# LogicUnity.TrackA.TargetAudit

Two targets of `Targets.lean` are satisfied by trivial instances, so as stated they do not
yet express the theorems they are named after.  Recorded here so that the next versions
are written against definitions, not parameters.

* `target_theoremD_trivial` : `Target_TheoremD_Statement` takes the function it is about as
  a parameter; `principalSum` itself satisfies it by `rfl`.  The content of Theorem D
  (A-R03) is that the top of the pointwise least `R₁`-copy of the forest `ps γ` is `P(γ)`;
  a statement needs `ps`, forests and least realizations defined.
* `target_level2_trivial` : `Target_Level2_R2_Bridge` is satisfied by the one-point class
  with rank `ε₀`.
-/

namespace LogicUnity.TrackA

theorem target_theoremD_trivial : Target_TheoremD_Statement R1Calculator.principalSum :=
  fun _ _ => rfl

theorem target_level2_trivial : Target_Level2_R2_Bridge Unit (fun _ => epsilon0) :=
  fun _ _ => ⟨⟨(), rfl⟩, ⟨epsilon0 + 1, fun _ => Order.lt_add_one_iff.2 le_rfl⟩⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.target_theoremD_trivial
#print axioms LogicUnity.TrackA.target_level2_trivial
