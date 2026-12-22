import LogicUnity.CrossRepo.RealizeCompletionOrbitCharts

/-!
# One active completion before and after orbit-row shortening

The admitted old charts and the completed charts are compared by
their projection and replies. The two resulting tests of minimality
are invariant on charts with the least first four entries.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.OrbitRows

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RealizeQiTrace RealizeTapeRecognition
open RealizeTapePointwise (read_pos read_lt)
open RoadmapFront (MinimalChart front exact_front)

variable {P : Pat} {r : Row × ℕ} {i j k n : ℕ} {xs ys : List ℕ} {H : Leveled}

variable (s : Step P k)
include s

theorem above_base : 2 ≤ k := by
  have v := s.suit
  have p := s.valid.starts
  by_contra! h
  interval_cases k
  · have e : P[0]'s.fit = ([0,1,2],1) := (p.getElem (by decide : 0 < base.length)).symm
    rw [e] at v;contradiction
  · have e : P[1]'s.fit = ([0,1,2,3],1) := (p.getElem (by decide : 1 < base.length)).symm
    rw [e] at v;contradiction

theorem choice_same (xs : List ℕ) : choice (reduce P) k xs = choice P k xs := by
  have l : k < (reduce P).length := by simpa using s.fit
  rw [choice,choice,List.getD_eq_getElem _ _ (by simpa [output] using l),
    List.getD_eq_getElem _ _ (by simpa [output] using s.fit)]
  simp only [output,List.getElem_map,row_same s.fit (active_eq s)]

theorem chosen_same (H : Leveled) (xs : List ℕ) :
    chosen H (reduce P) k xs = chosen H P k xs := by
  rw [chosen,chosen,choice_same s,ask_same s]

theorem project_same (ys : List ℕ) :
    project (reduce P) k ys = project P k ys := by
  simp only [project,length_reduce,shift,ask_same s]

theorem project_ground : Ground (project P k ys) ↔ Ground ys := by
  have l := above_base s
  have t := s.fit
  unfold Ground
  apply forall_congr'
  intro j
  apply forall_congr'
  intro b
  rw [read_project (by omega : j < P.length+2),shift,bump,if_neg (by omega)]

theorem replies_same (ys : List ℕ) :
    replies (reduce P) k ys = replies P k ys := by
  simp only [replies,ask_same s]

theorem splice_same (xs us : List ℕ) :
    splice (reduce P) k xs us = splice P k xs us := by
  have t := (step s.valid).mpr s
  simp only [splice,t.size,s.size,ask_same s,length_reduce]

theorem feasible_iff (H : Leveled) (xs us : List ℕ) :
    ((step s.valid).mpr s).Feasible H xs us ↔ s.Feasible H xs us := by
  simp only [Step.Feasible,row_same s.fit (active_eq s),ask_same s]

theorem forward_same (H : Leveled) (a : Admitted P xs) :
    forward H (reduce P) k xs = forward H P k xs := by
  have t := (step s.valid).mpr s
  rw [t.forward_eq H (admitted a),s.forward_eq H a,chosen_same s,splice_same s]

theorem completed_out (H : Leveled) (a : Admitted (target P k) ys) :
    Admitted (target (reduce P) k) ys := by
  have t := (step s.valid).mpr s
  have b := t.lift (admitted (s.projected H a)) ((feasible_iff s H _ _).mpr (s.observed H a))
  rwa [splice_same s,s.splice_split a.length] at b

theorem completed_iff (H : Leveled) (g : Ground ys) :
    Admitted (target P k) ys ↔ Admitted (target (reduce P) k) ys := by
  refine ⟨completed_out s H,fun a => ?_⟩
  have t := (step s.valid).mpr s
  have b := t.projected H a
  have f := t.observed H a
  rw [project_same s] at b f
  rw [replies_same s,feasible_iff s] at f
  have e := s.lift ((ground_iff s.valid ((project_ground s).mpr g)).mpr b) f
  have l := a.length
  rw [t.size,length_reduce,ask_same s,←s.size] at l
  rwa [s.splice_split l] at e

theorem completed_minimal_iff (H : Leveled) (g : Ground ys) :
    MinimalChart (target P k) ys ↔ MinimalChart (target (reduce P) k) ys := by
  constructor
  · intro m
    exact ⟨completed_out s H m.1,fun _ a b => m.2 _ ((completed_iff s H (g.down a b)).mpr a) b⟩
  · intro m
    exact ⟨(completed_iff s H g).mpr m.1,fun _ a b => m.2 _ (completed_out s H a) b⟩

theorem forward_front_iff (H : Leveled) (g : Ground xs) (a : Admitted P xs) :
    (xs ∈ front H P ∧ forward H P k xs ∉ front H (target P k)) ↔
    (xs ∈ front H (reduce P) ∧
      forward H (reduce P) k xs ∉ front H (target (reduce P) k)) := by
  have y : Ground (forward H P k xs) := (project_ground s).mp (by rw [s.old H a];exact g)
  rw [forward_same s H a,exact_front,exact_front,exact_front,exact_front,
    minimal_iff s.valid g,completed_minimal_iff s H y]

theorem reverse_front_iff (H : Leveled) (g : Ground ys) :
    (ys ∈ front H (target P k) ∧ project P k ys ∉ front H P) ↔
    (ys ∈ front H (target (reduce P) k) ∧
      project (reduce P) k ys ∉ front H (reduce P)) := by
  rw [project_same s,exact_front,exact_front,exact_front,exact_front,
    completed_minimal_iff s H g,minimal_iff s.valid ((project_ground s).mpr g)]

end LogicUnity.CrossRepo.RealizeCompletion.OrbitRows

#print axioms LogicUnity.CrossRepo.RealizeCompletion.OrbitRows.forward_same
#print axioms LogicUnity.CrossRepo.RealizeCompletion.OrbitRows.forward_front_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.OrbitRows.reverse_front_iff
