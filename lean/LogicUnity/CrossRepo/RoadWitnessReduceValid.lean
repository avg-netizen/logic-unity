import LogicUnity.CrossRepo.RoadWitnessReduce
import LogicUnity.CrossRepo.RawValidCompletionChain

/-!
# WITNESSES: every full completion of a valid tape is a `Step`

`step_of_valid` derives the syntactic data of `RoadWitnessReduce.Step` from validity, a
suitable row and nonempty requests, and identifies `comp` at the sorted requests with
`fullcomp`. `minimal_of_agree` is the reduction of WITNESSES to rows for every valid tape.
-/

namespace LogicUnity.CrossRepo.RoadWitnessReduce
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeTapeRecognition

variable {P : Pat}

theorem row_le_top {j : ℕ} {r : Row × ℕ} (row : RowAt j r) : ∀ x ∈ r.1, x ≤ j+1 := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem hx
  have sz := row.nontrivial
  have b : r.1.length-1 < r.1.length := by omega
  have last : r.1[r.1.length-1] = j+1 := by
    simpa only [fromEnd,List.getD_eq_getElem _ _ b] using row.next
  rcases eq_or_lt_of_le (show t ≤ r.1.length-1 by omega) with e|lt
  · subst e
    exact last.le
  · have k := List.pairwise_iff_getElem.mp row.increasing t (r.1.length-1) ht b lt
    omega

/-- **Every full completion of a valid tape at a suitable row with requests is a `Step`.** -/
theorem step_of_valid (v : Valid P) {k : ℕ} (idx : k < P.length)
    (suit : suitable P[k].1 = true) (ne : RealizeQiTrace.requests P k ≠ []) :
    ∃ l u a b A B T, Step P (k+1) l u a b A B T ∧ comp P (k+1) T = fullcomp P (k+1) := by
  have row := v.rows k idx
  obtain ⟨sz,l2⟩ := suitable_size row suit
  obtain ⟨glt,ghi,gA,gB⟩ := gap_bounds row suit
  have bound : gapHi P[k] ≤ P.length := by omega
  have sort := inserted_sort v (lo:=gapLo P[k]) bound
  have req : RealizeQiTrace.requests P k = RawBLPWellFormed.inserted P (gapLo P[k]) (gapHi P[k]) := by
    rw [RealizeQiTrace.requests,List.getD_eq_getElem _ _ idx]
  rw [← req] at sort
  obtain ⟨T,hT⟩ : ∃ T, T = (RealizeQiTrace.requests P k).insertionSort (· ≤ ·) := ⟨_,rfl⟩
  rw [← hT] at sort
  have idem : T.insertionSort (· ≤ ·) = T :=
    List.Pairwise.insertionSort_eq (sort.1.imp le_of_lt)
  have tl : 0 < T.length := by
    rw [hT,List.length_insertionSort]
    exact List.length_pos_iff.mpr ne
  -- the row
  have b1 : P[k].1.length-1 < P[k].1.length := by omega
  have last : P[k].1[P[k].1.length-1] = k+1+1 := by
    simpa only [fromEnd,List.getD_eq_getElem _ _ b1] using row.next
  have dl : (P[k].1.drop P[k].2).length = P[k].2+1 := by rw [List.length_drop]; omega
  have dne : P[k].1.drop P[k].2 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have dlast : (P[k].1.drop P[k].2).getLast dne = k+1+1 := by
    rw [List.getLast_eq_getElem,List.getElem_drop,← last]
    congr 1
    omega
  have split : P[k].1 = P[k].1.take P[k].2 ++ (P[k].1.drop P[k].2).dropLast ++ [k+1+1] := by
    rw [List.append_assoc,← dlast,List.dropLast_append_getLast dne,List.take_append_drop]
  obtain ⟨a,A,hA⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (show 0 < (P[k].1.take P[k].2).length by
      rw [List.length_take]; omega))
  obtain ⟨b,B,hB⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (show 0 < (P[k].1.drop P[k].2).dropLast.length by
      rw [List.length_dropLast,dl]; omega))
  rw [hA,hB] at split
  refine ⟨P[k].2,T.length,a,b,A,B,T,⟨by omega,?_,?_,?_,rfl,tl,idem,?_,?_,?_⟩,?_⟩
  · rw [Nat.add_sub_cancel,List.getElem?_eq_getElem idx,← split]
  · rw [← hA,List.length_take]; omega
  · rw [← hB,List.length_dropLast,dl]; omega
  · intro r hr x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hr
    rw [Nat.add_sub_cancel,List.length_take] at hj
    rw [List.getElem_take] at hx
    have := row_le_top (v.rows j (by omega)) x hx
    omega
  · intro x hx
    rw [← hA,← hB] at hx
    rcases List.mem_append.mp hx with h|h
    · have := gA x h; omega
    · exact (gB x h).2
  · intro x hx
    have := (sort.2 x hx).2
    omega
  · have c : comp P (k+1) T = comp P (k+1) (RealizeQiTrace.requests P k) := by
      unfold comp
      rw [idem,hT]
    rw [c,fullcomp,RealizeQiTrace.requests,List.getD_eq_getElem _ _ idx,Nat.add_sub_cancel,
      List.getElem?_eq_getElem idx]
    rfl

/-- **WITNESSES reduced to rows, for every valid tape.** -/
theorem minimal_of_agree (v : Valid P) {k : ℕ} (idx : k < P.length)
    (suit : suitable P[k].1 = true) (ne : RealizeQiTrace.requests P k ≠ []) :
    ∃ l u a b A B T, Step P (k+1) l u a b A B T ∧ ∀ ys,
      Admitted (fullcomp P (k+1)) ys → Minimal P (proj (k+1) u ys) →
      (∀ w w', AppFiniteSourceSupply.Row (RealizeTapeRecognition.read ys (k+1+1+u) + 1) w
          (smallPins (k+1) u a b A B ys) l →
        AppFiniteSourceSupply.Row (RealizeTapeRecognition.read ys (k+1+1+u) + 1) w'
          (smallPins (k+1) u a b A B ys) l →
        ∀ t ∈ T, actN (RealizeTapeRecognition.read ys (k+1+1+u) + 1) w
            (RealizeTapeRecognition.read ys t) =
          actN (RealizeTapeRecognition.read ys (k+1+1+u) + 1) w'
            (RealizeTapeRecognition.read ys t)) →
      Minimal (fullcomp P (k+1)) ys := by
  obtain ⟨l,u,a,b,A,B,T,st,e⟩ := step_of_valid v idx suit ne
  refine ⟨l,u,a,b,A,B,T,st,fun ys hy hmin agree => ?_⟩
  rw [← e] at hy ⊢
  exact st.minimal_of_agree v hy hmin agree

end LogicUnity.CrossRepo.RoadWitnessReduce

#print axioms LogicUnity.CrossRepo.RoadWitnessReduce.step_of_valid
#print axioms LogicUnity.CrossRepo.RoadWitnessReduce.minimal_of_agree
