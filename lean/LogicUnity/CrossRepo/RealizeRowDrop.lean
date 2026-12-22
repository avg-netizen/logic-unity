import LogicUnity.CrossRepo.RealizeRowSplitOrder
import LogicUnity.CrossRepo.RealizeTapePointwiseDescent

/-!
# Reducing a row on an orbit to its list of targets

For a row of stride k, its n = length − k arrows have sources
in the first n positions and targets after dropping k positions.
If the sources form the orbit of j, then f·j acts successively on
the targets. For the generator the converse holds at every cap.
The correspondence preserves the order used by the solver.
-/

namespace LogicUnity.CrossRepo.RealizeRowSolver

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open AppFiniteSourceSupply RealizeFiniteOrbits RoadWitnessRigid

variable {N k n : ℕ} {xs : List ℕ} {f j g : LTerm}

/-- Prefix and suffix lengths are allowed to overlap. -/
theorem drop_orbit (e : xs.length = n+k) (a : Row N j (xs.take n) 1)
    (h : Row N f xs k) : Row N (.dot f j) (xs.drop k) 1 := by
  have l : n ≤ xs.length := by omega
  have i : 0 < n := by
    have t := a.1.choose
    simpa only [List.length_take,min_eq_left l] using t
  have r : (xs.drop k).length = n := by rw [List.length_drop];omega
  have eq : (xs.take n).map (actN N f) = xs.drop k := by
    apply List.ext_getElem
    · simp [r,l]
    intro z p _
    rw [List.getElem_map,List.getElem_take,List.getElem_drop]
    simp only [List.length_map,List.length_take] at p
    simpa only [Nat.add_comm k z] using h.2 z (by omega)
  rw [←eq]
  exact a.transport f

theorem restore_orbit (e : xs.length = n+k) (a : Row N j (xs.take n) 1)
    (sig : sigN N f = sigN N j)
    (h : Row N (.dot f j) (xs.drop k) 1) : Row N f xs k := by
  have l : n ≤ xs.length := by omega
  have r : (xs.take n).length = n := by rw [List.length_take,min_eq_left l]
  have v : (xs.drop k).length = n := by rw [List.length_drop];omega
  obtain ⟨⟨p,s⟩,A⟩ := a
  obtain ⟨⟨u,t⟩,B⟩ := h
  have move (i : ℕ) (w : i < n) :
      actN N f ((xs.take n)[i]'(by omega)) = (xs.drop k)[i]'(by omega) := by
    induction i with
    | zero =>
      rw [←s,←t,sigN_app]
    | succ i ih =>
      have d := actN_app N f j ((xs.take n)[i]'(by omega))
      rw [A i (by omega),ih (by omega),B i (by omega)] at d
      exact d.symm
  refine ⟨⟨by omega,sig.trans (by rw [s,List.getElem_take])⟩,fun i b => ?_⟩
  have m := move i (by omega)
  simpa only [List.getElem_take,List.getElem_drop,Nat.add_comm k i] using m

theorem drop_pred (e : xs.length = n+k) (a : Row N .gen (xs.take n) 1)
    (s : sigN N .gen = 0) (gpos : 1 ≤ sigN N g) (h : Row N g (xs.drop k) 1) :
    ∃ f, Row N f xs k ∧ evalL N f + 1 = evalL N g := by
  obtain ⟨f,b,d,c⟩ := pred_word (gpos.trans (sigN_le N g)) gpos
  refine ⟨f,restore_orbit e a (c.trans s.symm) ?_,d⟩
  rw [←check_iff,check_eq b,check_iff]
  exact h

theorem orbit_zero (_e : xs.length = n+k) (a : Row N .gen (xs.take n) 1)
    (s : sigN N .gen = 0) (h : Row N f xs k) : sigN N f = 0 := by
  obtain ⟨_,d⟩ := a.1
  rw [List.getElem_take] at d
  exact h.1.choose_spec.trans (d.symm.trans s)

/-- The two solver outputs are successive positive residues
on the actual last-pin table. -/
theorem drop_first {p : ℕ} (e : xs.length = n+k)
    (a : Row (p+1) .gen (xs.take n) 1) (s : sigN (p+1) .gen = 0)
    (b : ∀ i ∈ xs, i ≤ p) (m : p ∈ xs.drop k)
    (l : ∀ i ∈ xs.drop k, 0 < i)
    (u : witness xs k = some f) (v : witness (xs.drop k) 1 = some g) :
    evalL (p+1) f + 1 = evalL (p+1) g := by
  obtain ⟨d,t⟩ := witness_first u (List.mem_of_mem_drop m) b
  obtain ⟨h,j⟩ := witness_first v m (fun _ y => b _ (List.mem_of_mem_drop y))
  have pos : 1 ≤ sigN (p+1) g := h.1.choose_spec.symm ▸ l _ (List.getElem_mem h.1.choose)
  obtain ⟨r,z,q⟩ := drop_pred e a s pos h
  have one := t r z
  have two := j _ (drop_orbit e a d)
  rw [succ_residue (Nat.succ_pos _) (orbit_zero e a s d)] at two
  exact le_antisymm ((Nat.add_le_add_right one 1).trans_eq q) two

/-- When comparing only occurrence, a common larger cap suffices. -/
theorem drop_iff (e : xs.length = n+k)
    (a : Row N .gen (xs.take n) 1) (s : sigN N .gen = 0)
    (b : ∀ i ∈ xs, i < N) (l : ∀ i ∈ xs.drop k, 0 < i) :
    (witness xs k).isSome = true ↔ (witness (xs.drop k) 1).isSome = true := by
  rw [witness_at b,witness_at (N:=N) (fun _ h => b _ (List.mem_of_mem_drop h))]
  constructor
  · rintro ⟨f,d⟩; exact ⟨_,drop_orbit e a d⟩
  · rintro ⟨g,d⟩
    have pos := (l _ (List.getElem_mem d.1.choose)).trans_eq d.1.choose_spec.symm
    obtain ⟨f,r,_⟩ := drop_pred e a s pos d
    exact ⟨f,r⟩

end LogicUnity.CrossRepo.RealizeRowSolver

#print axioms LogicUnity.CrossRepo.RealizeRowSolver.drop_orbit
#print axioms LogicUnity.CrossRepo.RealizeRowSolver.drop_first
#print axioms LogicUnity.CrossRepo.RealizeRowSolver.drop_iff
