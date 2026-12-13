import LogicUnity.Lanes.AstraA7.OrbitCross
import LogicUnity.Lanes.AstraA8.WideCompletion
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- A long even row of the lower step cannot be born in completion. -/
def Usual (r : R) := 8≤r.1.length → r.1.length≤2*r.2+1
def RegularRows (P : Pat) := ∀ t∈P,Usual t

theorem RegularRows.append (p : RegularRows P) (q : RegularRows Q) :
    RegularRows (P++Q) :=
  fun t a=>(List.mem_append.mp a).elim (p t) (q t)

theorem RegularRows.map (p : RegularRows P) (f) : RegularRows (P.map (mapRow f)) := by
  intro r h
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
  simpa [Usual,mapRow] using p u m

theorem RegularRows.repeat (p : RegularRows P) (i k) : RegularRows (copies i P k) := by
  induction k with
  | zero => simp [RawTransientClosure.copies,RegularRows]
  | succ k ih => exact ih.append (p.map _)

theorem regular_faces (u : RowAt i r) (a : suitable r.1=true) (T : Row) :
    RegularRows (compBlock r i T) := by
  have len := (suitable_size u a).1
  rw [Wide.faces]
  intro t m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨k,h,rfl⟩ := List.mem_map.mp m
    have := List.mem_range.mp h
    simp only [Usual,List.length_append,List.length_take,List.length_dropLast,
      List.length_drop,List.length_range'];omega
  obtain rfl := List.mem_singleton.mp m
  simp only [Usual,List.length_append,List.length_take,List.length_dropLast,
    List.length_drop,List.length_range'];omega

theorem RegularRows.expand (p : RegularRows P) (v : Valid P) (le : k≤P.length)
    (d : RegularRows D) : RegularRows (Wide.expand P k D) := by
  induction k generalizing D with
  | zero => exact d
  | succ k ih =>
    have u : k<P.length := le
    rw [Wide.expand,List.getD_eq_getElem _ _ u]
    apply ih u.le
    split
    next h => exact (regular_faces (v.rows k u) h _).append (d.map _)
    exact fun r m=>(List.mem_cons.mp m).elim
      (fun e=>e.symm ▸ p _ (List.getElem_mem u)) (d r)

theorem regular_call (p : RegularRows P.dropLast) (v : Valid P)
    (s : StepR rawStep Q P) : RegularRows Q := by
  obtain ⟨m,go⟩ := s
  cases c : Raw.case P with
  | zero => exact (step_zero c go).elim
  | del => rwa [step_del c go]
  | successor => rwa [step_succ c go]
  | limit =>
    obtain ⟨Y,a,rfl,a3,aY⟩ := limit_node v c
    rw [List.dropLast_concat] at p
    rw [node_step v a3 aY m] at go
    cases go
    exact RegularRows.append (fun _ h=>p _ (List.mem_of_mem_take h))
      (RegularRows.repeat (fun _ h=>p _ (List.mem_of_mem_drop h)) _ _)
  | M =>
    rcases nil_or_last P with rfl|⟨Y,r,rfl⟩
    · have := v.base_len;contradiction
    have sz := case_nonzero_size v (by rw [c];decide)
    rw [List.length_append,List.length_singleton] at sz
    have ma : M (Y++[r])=some Q := (show m=0 ∧ M (Y++[r])=some Q by
      simpa [rawStep,c] using go).2
    obtain ⟨a,b,rfl⟩ := (Wide.M_iff v (by omega)).mp ma
    have w := copied_valid v ((Wide.copy_iff v (by omega)).mpr ⟨a,b,rfl⟩)
    rw [List.dropLast_concat] at p
    have t : RegularRows (Wide.image Y r) := p.append (RegularRows.map
      (fun _ h=>p _ (List.mem_of_mem_drop (List.mem_of_mem_take h))) _)
    exact t.expand w le_rfl (by simp [RegularRows])

#print axioms RegularRows.append
#print axioms RegularRows.map
#print axioms RegularRows.repeat
#print axioms regular_faces
#print axioms RegularRows.expand
#print axioms regular_call
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
