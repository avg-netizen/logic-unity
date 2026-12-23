import LogicUnity.CrossRepo.RawValidCallOrder

namespace LogicUnity.CrossRepo.DotRankWidthUpperPassive

open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawCallOrder

def Width (n : ℕ) (P : Pat) := ∀ r∈P, r.1.length≤n

private theorem width_mono {n : ℕ} {P Q : Pat} (W : Width n P) (S : Q ⊆ P) :
    Width n Q := fun r R=>W r (S R)

theorem width_copy {n : ℕ} {P Q : Pat} (W : Width n P)
    (C : copied P=some Q) : Width n Q := by
  unfold copied at C
  split at C
  · contradiction
  · cases E : P.getLast? with
    | none => simp [E] at C
    | some r =>
      obtain ⟨s,l⟩ := r
      simp only [E] at C
      change (if s.length<l+2 ∨ cutLo (s,l)<1 then none else
        (optMap (remap (s,l)) (spanRows P (s,l))).map (P.dropLast++·))=some Q at C
      split at C
      · contradiction
      obtain ⟨D,A,F⟩ := Option.map_eq_some_iff.mp C
      have Rel := optMap_rel _ A
      rw [←F]
      intro t H
      rcases List.mem_append.mp H with H|H
      · exact W _ ((List.dropLast_sublist _).subset H)
      · obtain ⟨j,J,rfl⟩ := List.mem_iff_getElem.mp H
        have I : j<(spanRows P (s,l)).length := Rel.length_eq.symm ▸ J
        have M := Rel.get I J
        change remap (s,l) (spanRows P (s,l))[j]=some D[j] at M
        obtain ⟨v,B,G⟩ := Option.map_eq_some_iff.mp M
        rw [←G,←ap_length B]
        exact W _ (((List.take_sublist ..).trans (List.drop_sublist ..)).subset
          (List.getElem_mem I))

theorem width_estep {n p : ℕ} {P Q : Pat} (N : 3≤n) (W : Width n P)
    (E : Estep p P=some Q) : Width n Q := by
  apply width_copy _ E
  intro r H
  rcases List.mem_append.mp H with H|H
  · exact W _ H
  · obtain rfl := List.mem_singleton.mp H
    exact N

theorem width_eiter {n p m : ℕ} {P Q : Pat} (N : 3≤n) (W : Width n P)
    (E : Eiter p m P=some Q) : Width n Q := by
  induction m generalizing P with
  | zero =>
    have A : P=Q := Option.some.inj E
    exact A ▸ W
  | succ m IH =>
    obtain ⟨D,A,B⟩ := Option.bind_eq_some_iff.mp E
    exact IH (width_estep N W A) B

theorem width_expansion {n m : ℕ} {P Q : Pat} (N : 3≤n) (W : Width n P)
    (F : E P m=some Q) : Width n Q := by
  unfold E at F
  cases O : P.getLast? with
  | none => simp [O] at F
  | some r =>
    obtain ⟨s,l⟩ := r
    exact width_eiter N (width_mono W (List.dropLast_sublist _).subset) (by simpa [O] using F)

/-- In the actual call tree, only M can introduce a wider row.
The copy phase of M also preserves width by width_copy. -/
theorem width_passive_step {n k : ℕ} {P Q : Pat} (N : 3≤n) (W : Width n P)
    (C : case P≠.M) (S : rawStep P k=some Q) : Width n Q := by
  cases E : case P with
  | zero => simp [rawStep,E] at S
  | del =>
    have R : P.dropLast=Q := (by simpa [rawStep,E] using S : k=0 ∧ P.dropLast=Q).2
    exact R ▸ width_mono W (List.dropLast_sublist _).subset
  | successor =>
    have R : P.dropLast=Q := (by simpa [rawStep,E] using S : k=0 ∧ P.dropLast=Q).2
    exact R ▸ width_mono W (List.dropLast_sublist _).subset
  | limit => exact width_expansion N W (by simpa [rawStep,E] using S)
  | M => exact (C E).elim

#print axioms width_copy
#print axioms width_passive_step

end LogicUnity.CrossRepo.DotRankWidthUpperPassive
