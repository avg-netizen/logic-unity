import LogicUnity.CrossRepo.FiniteDiagonal

/-! Two constraints on anchors in signed extension games. -/
namespace LogicUnity.CrossRepo
open Ordinal OriginalProblems.Patterns Proofs.N61
private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- An extension game with k+2 challenge coordinates preserves the strict
upper bound given by the next point of level k over a named anchor. -/
theorem level_barrier (hR : presents (· ≤ 1) true R) {p x : O} (k : ℕ)
    {n : ℕ} {v w : ℕ → O} {i j : ℕ} (hi : i<n) (hj : j<n)
    (vi : v i=p) (wi : w i=x) (wj : w j<nextEpsLevel hR x k)
    (H : ∀ u : Fin (k+2) → O, ∃ g : Fin (k+2) → O,
      AgreeMatrices R 1 true (k+2+n) (push (k+2) u v) (push (k+2) g w)) :
    v j<nextEpsLevel hR p k := by
  obtain ⟨u,start,_,force⟩ := finite_level_obstruction hR p k
  obtain ⟨g,G⟩ := H u
  have ms : nextEpsLevel hR x k ≤ g 0 := by
    apply force x g
    apply project_agreement G
    intro r hr
    by_cases small : r<k+2
    · exact ⟨r,by omega,by simp [push,small],by simp [push,small]⟩
    · have eq : r=k+2 := by omega
      subst r
      refine ⟨k+2+i,by omega,?_,?_⟩ <;> simp [push,vi,wi]
  have order : u 0 ≤ v j ↔ g 0 ≤ w j := by
    have cmp := G (.le 0 (k+2+j)) ⟨by omega,by omega⟩
    simpa [Matrix.eval,push] using cmp
  exact (lt_of_not_ge (order.not.mpr (wj.trans_le ms).not_ge)).trans_eq start

/-- The same challenge also preserves the upper bound including its endpoint. -/
theorem level_barrier_le (hR : presents (· ≤ 1) true R) {p x : O} (k : ℕ)
    {n : ℕ} {v w : ℕ → O} {i j : ℕ} (hi : i<n) (hj : j<n)
    (vi : v i=p) (wi : w i=x) (wj : w j ≤ nextEpsLevel hR x k)
    (H : ∀ u : Fin (k+2) → O, ∃ g : Fin (k+2) → O,
      AgreeMatrices R 1 true (k+2+n) (push (k+2) u v) (push (k+2) g w)) :
    v j ≤ nextEpsLevel hR p k := by
  obtain ⟨u,start,_,force⟩ := finite_level_obstruction hR p k
  obtain ⟨g,G⟩ := H u
  have ms : nextEpsLevel hR x k ≤ g 0 := by
    apply force x g
    apply project_agreement G
    intro r hr
    by_cases small : r<k+2
    · exact ⟨r,by omega,by simp [push,small],by simp [push,small]⟩
    · have eq : r=k+2 := by omega
      subst r
      refine ⟨k+2+i,by omega,?_,?_⟩ <;> simp [push,vi,wi]
  have order : v j ≤ u 0 ↔ w j ≤ g 0 := by
    have cmp := G (.le (k+2+j) 0) ⟨by omega,by omega⟩
    simpa [Matrix.eval,push] using cmp
  exact (order.mpr (wj.trans ms)).trans_eq start

/-- One unrestricted challenge recovers unbounded reach of each anchor. -/
theorem anchor_intersection (hR : presents (· ≤ 1) true R)
    {n : ℕ} {v w : ℕ → O} {i : ℕ} (hi : i<n) (X : w i∈allEpsLevels R)
    (H : ∀ u : Fin 1 → O, ∃ g : Fin 1 → O,
      AgreeMatrices R 1 true (1+n) (push 1 u v) (push 1 g w)) :
    v i∈allEpsLevels R := by
  rw [iv6_all_levels_eq_unbounded hR] at X ⊢
  intro z vz
  obtain ⟨g,G⟩ := H (fun _ => z)
  have order : v i ≤ z ↔ w i ≤ g 0 := by
    simpa [Matrix.eval,push] using G (.le (1+i) 0) ⟨by omega,by omega⟩
  have edge : R 1 (v i) z ↔ R 1 (w i) (g 0) := by
    simpa [Matrix.eval,push] using G (.row 1 (1+i) 0) ⟨by omega,by omega⟩
  exact edge.mpr (X (g 0) (order.mp vz))

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.level_barrier
#print axioms LogicUnity.CrossRepo.level_barrier_le
#print axioms LogicUnity.CrossRepo.anchor_intersection
