import LogicUnity.CrossRepo.RealizeFiniteOrbits

/-!
# The residue order selected by the row solver

The comparison takes place at the cut of the tests.  For a single
positive row this is the successor of its last (largest) pin.
-/

namespace LogicUnity.CrossRepo.RealizeRowSolver

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteSourceSupply

private theorem range_first {n i j : ℕ} {p : ℕ → Bool}
    (s : (List.range n).find? p = some i) (b : j < n) (g : p j) : i ≤ j := by
  obtain ⟨_,as,bs,e,h⟩ := List.find?_eq_some_iff_append.mp s
  have m := List.mem_range.mpr b
  rw [e,List.mem_append,List.mem_cons] at m
  rcases m with a|rfl|a
  · exact False.elim (by simpa [g] using h _ a)
  · exact le_rfl
  have o := List.pairwise_lt_range (n:=n)
  rw [e,List.pairwise_append,List.pairwise_cons] at o
  exact (o.2.1.1 j a).le

variable {T : List Test} {w v : LTerm} {xs : List ℕ} {k p : ℕ}

/-- The actual numeral returned, together with its numerical optimality. -/
theorem solve_first (s : solve T = some w) :
    w = shiftWord (evalL (cut T) w - 1) ∧
    ∀ v, passes T v = true → evalL (cut T) w ≤ evalL (cut T) v := by
  rw [solve,choices,List.find?_map,Option.map_eq_some_iff] at s
  obtain ⟨i,h,rfl⟩ := s
  have b := List.mem_range.mp (List.mem_of_find?_eq_some h)
  rw [shiftWord_eval,positiveResidue_identity (by omega) b]
  refine ⟨rfl,fun v a => ?_⟩
  obtain ⟨l,u⟩ := evalL_range (cut T) v
  have d : evalL (cut T) v = evalL (cut T) (shiftWord (evalL (cut T) v - 1)) := by
    rw [shiftWord_eval,Nat.sub_add_cancel l,positiveResidue_identity l u]
  have g : passes T (shiftWord (evalL (cut T) v - 1)) := by
    simpa only [passes,check_eq d] using a
  exact Nat.succ_le_of_lt (lt_of_le_of_lt
    (range_first h (j:=evalL (cut T) v - 1) (by omega) g) (by omega))

theorem cut_eq (m : p ∈ xs) (h : ∀ i ∈ xs, i ≤ p) :
    cut [⟨xs,k,true⟩] = p+1 := by
  have u (ys : List ℕ) (e : ∀ i ∈ ys, i ≤ p) : ys.foldr max 0 ≤ p := by
    induction ys with
    | nil => exact Nat.zero_le _
    | cons y ys ih =>
      exact max_le (e _ (.head _)) (ih fun i b => e i (.tail _ b))
  simpa [cut] using congrArg Nat.succ (le_antisymm (u _ h) (mem_max m))

/-- Comparison to every feasible word, not just another solver output. -/
theorem witness_first (s : witness xs k = some w)
    (m : p ∈ xs) (h : ∀ i ∈ xs, i ≤ p) :
    Row (p+1) w xs k ∧
      ∀ v, Row (p+1) v xs k → evalL (p+1) w ≤ evalL (p+1) v := by
  let t : Test := ⟨xs,k,true⟩
  have c : cut [t] = p+1 := cut_eq m h
  have e (v : LTerm) : passes [t] v = true ↔ Row (p+1) v xs k := by
    simp only [passes,c,List.all_cons,List.all_nil,Bool.and_true,beq_iff_eq]
    exact check_iff ..
  change solve [t] = some w at s
  have g := (solve_first s).2
  rw [c] at g
  exact ⟨(e _).mp (List.find?_some s),fun v l => g v ((e v).mpr l)⟩

end LogicUnity.CrossRepo.RealizeRowSolver

#print axioms LogicUnity.CrossRepo.RealizeRowSolver.solve_first
#print axioms LogicUnity.CrossRepo.RealizeRowSolver.witness_first
