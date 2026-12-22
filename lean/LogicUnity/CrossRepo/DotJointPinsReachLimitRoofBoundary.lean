import LogicUnity.CrossRepo.DotJointPinsReachLimitTerminalSubstitution

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRoofBoundary
open JointPins JointPinsClosure JointPinsCoreLocation
open JointPinsRoom JointPinsSlidingDichotomy
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- There cannot be any positive age above the immediate
successor if the preceding point is fixed as a parameter. -/
theorem adjacent_age_forces_equal (K : a ⋖ b) (H : Age a b c) : c = b := by
  classical
  apply H.le.antisymm'
  by_contra! J
  let F : Finset Ω := {a,b}
  obtain ⟨f,P⟩ := JointPins.E.respond H F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    exact m.elim (fun E => E.trans_lt (K.lt.trans J)) (fun E => E.trans_lt J))
  have A : f a = a := P.pin 0 (by decide) (by simp [F,cons])
  have X := A.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) K.lt)
  exact K.2 X (P.bound _ (by simp [F]))

/-- A proper input adjacent to the left roof can only face
an output adjacent to the right roof, at arbitrary row width. -/
theorem adjacent_input_forces_adjacent_output (e : E n x y)
    (I : i < n) (K : x i ⋖ x n) : y i ⋖ y n := by
  classical
  refine ⟨e.shape.right _ _ I le_rfl,?_⟩
  intro z L R
  let F : Finset Ω := {y i,z}
  obtain ⟨f,P⟩ := e.respond F (by
    intro p m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    exact m.elim (fun E => E.trans_lt (L.trans R)) (fun E => E.trans_lt R))
  have A := P.pin _ I.le (show y i ∈ F by simp [F])
  exact K.2 (A.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) L))
    (P.bound _ (by simp [F]))

theorem adjacent_hinge_age_has_no_interior_row (e : E n x y)
    (I : i < n) (K : x i ⋖ b) (H : Age (x i) b (x n)) :
    y i ⋖ y n :=
  adjacent_input_forces_adjacent_output e I ((adjacent_age_forces_equal K H).symm ▸ K)

#print axioms adjacent_age_forces_equal
#print axioms adjacent_input_forces_adjacent_output
#print axioms adjacent_hinge_age_has_no_interior_row
end LogicUnity.CrossRepo.DotJointPinsReachLimitRoofBoundary
