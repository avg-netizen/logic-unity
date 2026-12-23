import LogicUnity.CrossRepo.DotWitnessReverseTerminalCompress

namespace LogicUnity.CrossRepo.DotWitnessReverseTerminalDeficit

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open AppMixedSuffix ReflectionCompletion RawOrderedCopy RawBLPWellFormed
open RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeCompletion RoadmapFront
open DotWitnessReverseTerminalCompress

variable {H : Leveled} {P : Pat} {k : ℕ} {xs us : List ℕ}

/-- At a genuinely pointwise-minimal completion of a terminal row,
no realizing pure word can put the last observed zero alone at the
roof above a sparse deficit. The proof shrinks the original chart's
roof and weakly lowers the whole reply list by one actual word,
so simultaneous requests are covered. -/
theorem minimal_terminal_deficit (s : Step P k) (X : Admitted P xs)
    (Terminal : k+1 = P.length) {p d : ℕ} (Roof : read xs (k+2) = p)
    {w : LTerm} (Shape : evalL (p+1) w = 2^p-d)
    (W : RowActs (initial H) (term (initial H) (root H) w)
      ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2)
    (Replies : ((ask P k).map (read xs)).map ((initial H).act (term (initial H) (root H) w)) = us)
    (M : splice P k xs us ∈ front H (target P k)) :
    2^(p-2) ≤ d := by
  by_contra! D
  have F : s.Feasible H xs us := ⟨_,W,Replies⟩
  have N : us ≠ [] := fun E => s.nz (F.len.symm.trans (by rw [E]; rfl))
  obtain ⟨a,A⟩ := List.exists_mem_of_ne_nil _ N
  have ⟨Low,High⟩ := in_gap.mp ((s.interval X F).subset A)
  rw [Roof] at High
  have Owner : read xs (k+1) < p-1 := by omega
  have Room : 2*d < 2^(p-1) := by
    rw [show p-1=(p-2)+1 by omega,pow_succ,Nat.mul_two]
    omega
  obtain ⟨ys,vs,Y,G,L,Ne,L'⟩ := terminal_compress s X Terminal Roof Owner (by omega) Room Shape W Replies
  have S := s.lift Y G
  have T := (s.compare S.length (s.lift X F).length).mpr (by
    rw [s.project_splice Y.length,s.project_splice X.length,
      s.replies_splice _ G.len,s.replies_splice _ F.len]
    exact ⟨L,L'⟩)
  have E := ((exact_front H).mp M).2 _ S T
  have J := congrArg (project P k) E
  rw [s.project_splice Y.length,s.project_splice X.length] at J
  exact Ne J

#print axioms minimal_terminal_deficit

end LogicUnity.CrossRepo.DotWitnessReverseTerminalDeficit
