import LogicUnity.CrossRepo.DotWitnessReversePartialOnto

namespace LogicUnity.CrossRepo.DotWitnessReverseAtomicExact

open LogicUnity.TrackA.Raw
open AppDyadicCritical (Leveled)
open RawOrderedCopy RealizeCompletion RoadmapFront
open DotWitnessReversePartialCut DotWitnessReversePartialSnoc DotWitnessReversePartialOnto
open DotWitnessReverseAtomicVerdict

variable {P : Pat} {k : ℕ} {S : Row} {H : Leveled}

/-- An actual prefix-minimal chart extends to a final minimal chart with
the same labels on the original tape. Each new singleton is realized
and then minimized without changing its prior minimal projection. -/
theorem extend_prefix {T U : Row} (C : Cut P k (T++U)) {z : List ℕ}
    (Z : z ∈ front H (cutTape P k T)) :
    ∃ y ∈ front H (cutTape P k (T++U)),
      cutProject P k (T++U).length y = cutProject P k T.length z := by
  induction U using List.reverseRecOn with
  | nil => exact ⟨z,by simpa using Z,by simp⟩
  | append_singleton U x IH =>
    have CutAll : Cut P k ((T++U)++[x]) := by simpa only [List.append_assoc] using C
    have C0 := cut_prefix CutAll
    obtain ⟨y,Y,E⟩ := IH C0
    obtain ⟨C1,Eq⟩ := next_atomic CutAll
    obtain ⟨w,W,D⟩ := cut_front_onto H C1 (by simp) Y
    refine ⟨w,?_,?_⟩
    · rw [←List.append_assoc,←Eq]
      exact W
    · have R := project_snoc C0 w
      rw [List.length_singleton] at D
      rw [D,E] at R
      rw [←List.append_assoc,List.length_append,List.length_singleton,←R]

def AtomicBad (H : Leveled) (P : Pat) (k : ℕ) (S : Row) : Prop :=
  ∃ T x U, S = (T++[x])++U ∧
    ∃ y ∈ front H (cutTape (cutTape P k T) (k+T.length) [x]),
      cutProject (cutTape P k T) (k+T.length) 1 y ∉ front H (cutTape P k T) ∧
      cutProject P k (T.length+1) y ∉ front H P

/-- A full failure is exactly a bad one-request transition on its own
sorted chain whose projection still gives a nonminimal original chart.
The last qualification matters: some partial failures lose minimality
only in previously inserted coordinates. -/
theorem full_failure_iff_atomic (s : Step P k) (H : Leveled) :
    ¬ Descends H P k ↔ AtomicBad H P k (ask P k) := by
  classical
  have C : Cut P k (ask P k) := ⟨s.valid,s.fit,s.suit,s.gap.1,s.gap.2⟩
  have Eq : cutTape P k (ask P k) = target P k := (cut_shape C).trans s.shape.symm
  constructor
  · intro F
    unfold Descends at F
    push Not at F
    obtain ⟨y,Y,No⟩ := F
    obtain ⟨T,x,U,Q,_,z,Z,B,V⟩ := local_witness C (Eq.symm ▸ Y) No
    refine ⟨T,x,U,Q,z,Z,B,?_⟩
    intro K
    apply No
    change cutProject P k (ask P k).length y ∈ front H P
    exact V ▸ K
  · rintro ⟨T,x,U,Q,z,Z,_,V⟩
    have C' : Cut P k ((T++[x])++U) := Q ▸ C
    have CP : Cut P k (T++[x]) := ⟨s.valid,s.fit,s.suit,
      (List.pairwise_append.mp C'.ord).1,
      fun a A => C'.window a (List.mem_append_left _ A)⟩
    have EE := (next_atomic CP).2
    obtain ⟨y,Y,D⟩ := extend_prefix C' (EE ▸ Z)
    rw [←Q,Eq] at Y
    rw [←Q,List.length_append,List.length_singleton] at D
    intro Full
    have FY : cutProject P k (ask P k).length y ∈ front H P := Full y Y
    exact V (D ▸ FY)

#print axioms extend_prefix
#print axioms full_failure_iff_atomic

end LogicUnity.CrossRepo.DotWitnessReverseAtomicExact
