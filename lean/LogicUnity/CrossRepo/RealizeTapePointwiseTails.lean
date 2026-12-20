import LogicUnity.CrossRepo.RealizeTapePointwiseCounter

/-!
# Obstructions inherited by longer tapes

The new rows may use any strides, provided their parts in the old
positions prescribe at most one image each. This condition holds
in particular for arbitrary tails of triples. The finite prefix
tests agree throughout the old positions and rejection propagates
without any totality assumption.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (mem_max)
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open AppDyadicCritical (Leveled)

variable {P Q R : Pat} {xs ys : List ℕ} {n k i a : ℕ}

/-- A sorted partial row specifying at most one image always passes. -/
theorem Pass.short (h : xs.Pairwise (· < ·)) (s : xs.length ≤ k+1) (p : 0 < k) :
    Pass xs k := by
  by_cases e : xs = []
  · exact .inl e
  have t := List.length_pos_iff.mpr e
  let top := xs.foldr max 0 + 1
  have b : ∀ j ∈ xs, j < top := fun _ m => Nat.lt_succ_of_le (mem_max m)
  let y := if hk : k < xs.length then xs[k] else top
  have l : xs[0] < y := by
    unfold y
    split
    · exact List.pairwise_iff_getElem.mp h _ _ _ _ p
    · exact b _ (List.getElem_mem _)
  have u : y < top+1 := by
    unfold y
    split
    · exact (b _ (List.getElem_mem _)).trans (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _
  obtain ⟨w,c,v⟩ := finite_pair l u
  refine .inr ((witness_at (N:=top+1) (fun _ m => (b _ m).trans (Nat.lt_succ_self _)) k).mpr
    ⟨w,⟨t,c⟩,?_⟩)
  intro j m
  obtain rfl : j = 0 := by omega
  have d : k < xs.length := by omega
  simpa only [y,dif_pos d,Nat.zero_add] using v

theorem Project.smaller (h : Project Q xs) (v : Valid P) (s : P ⊆ Q)
    (l : xs.length ≤ P.length+2) : Project P xs :=
  ⟨v,l,h.sorted,fun r m => h.rows r (s m)⟩

theorem take_admitted (h : Admitted Q ys) (v : Valid P) (s : P <+: Q) :
    Admitted P (ys.take (P.length+2)) := by
  have l : P.length+2 ≤ ys.length := h.length ▸ Nat.add_le_add_right s.length_le _
  exact (finished (List.length_take_of_le l)).mp
    ((restrict h (List.take_prefix _ _)).smaller v s.subset (List.length_take_le ..))

theorem pool_prefix (e : pool Q n ≠ []) (v : Valid P) (s : P <+: Q) : pool P n ≠ [] := by
  obtain ⟨a,b⟩ := selected e
  refine List.ne_nil_of_mem (in_pool.mpr ⟨take_admitted a v s,fun _ m => ?_⟩)
  exact (le_last a (List.mem_of_mem_take m)).trans b

def Sparse (P R : Pat) : Prop :=
  ∀ r ∈ R, (r.1.filter (fun j => j < P.length+2)).length ≤ r.2+1

theorem Sparse.project (v : Valid P) (w : Valid (P ++ R)) (q : Sparse P R)
    (l : xs.length ≤ P.length+2) : Project (P ++ R) xs ↔ Project P xs := by
  refine ⟨fun h => h.smaller v (List.prefix_append ..).subset l,fun h =>
    ⟨w,l.trans (by simp),h.sorted,fun r m => ?_⟩⟩
  have row : r.1.Pairwise (· < ·) ∧ 0 < r.2 := by
    obtain ⟨i,d,rfl⟩ := List.mem_iff_getElem.mp m
    exact ⟨(w.rows i d).increasing,(w.rows i d).step_pos⟩
  rcases List.mem_append.mp m with m|m
  · exact h.rows r m
  apply Pass.short (pins_sorted row.1 h.sorted) _ row.2
  have eq : (r.1.filter (fun j => j < P.length+2)).filter (fun j => j < xs.length) =
      r.1.filter (fun j => j < xs.length) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro j _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  rw [pins,List.length_map,←eq]
  exact List.filter_sublist.length_le.trans (q r m)

theorem Sparse.parts_eq (v : Valid P) (w : Valid (P ++ R)) (q : Sparse P R)
    (u : i < P.length+2) : parts (P ++ R) n i = parts P n i := by
  unfold parts
  apply List.filter_congr
  intro s m
  have l := (List.mem_sublistsLen.mp m).2
  rw [Bool.eq_iff_iff,localCheck_iff,localCheck_iff]
  exact q.project v w (by omega)

theorem Sparse.low_eq (v : Valid P) (w : Valid (P ++ R)) (q : Sparse P R)
    (u : i < P.length+2) : low (P ++ R) n i = low P n i := by
  simp only [low,best,q.parts_eq v w u]

theorem Sparse.envelope_eq (v : Valid P) (w : Valid (P ++ R)) (q : Sparse P R) :
    (envelope (P ++ R) n).take (P.length+2) = envelope P n := by
  rw [envelope,←List.map_take,List.take_range,min_eq_left (by simp),envelope]
  exact List.map_congr_left (fun _ m => q.low_eq v w (List.mem_range.mp m))

theorem Sparse.reject (v : Valid P) (w : Valid (P ++ R)) (q : Sparse P R)
    (h : simultaneous P n = false) : simultaneous (P ++ R) n = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have a := take_admitted ((check_iff _ _).mp e) v (List.prefix_append ..)
  rw [q.envelope_eq v w] at a
  exact Bool.noConfusion (h.symm.trans ((check_iff _ _).mpr a))

theorem Sparse.extend (H : Leveled) (w : Valid (P ++ R)) (q : Sparse P R)
    (a : Admitted P xs) : ∃ ys, Admitted (P ++ R) ys ∧ xs <+: ys :=
  ((q.project a.valid w a.length.le).mpr ((finished a.length).mpr a)).extend H

theorem Sparse.least (H : Leveled) (v : Valid P) (q : Sparse P R)
    (h : Least (P ++ R) ys) : Least P (ys.take (P.length+2)) := by
  have b := take_admitted h.1 v (List.prefix_append ..)
  refine ⟨b,fun xs a => (pointwise_iff (b.length.trans a.length.symm)).mpr ?_⟩
  obtain ⟨zs,c,s⟩ := q.extend H h.1.valid a
  intro i l
  rw [read_prefix (List.take_prefix _ _) l,read_prefix s (l.trans_eq
    (b.length.trans a.length.symm))]
  exact (pointwise_iff (h.1.length.trans c.length.symm)).mp
    (h.2 _ c) i (l.trans_le (List.take_prefix _ _).length_le)

/-- A triple in the tail cannot have its last position in the prefix. -/
theorem sparse_triples (w : Valid (P ++ R)) (t : ∀ r ∈ R, r.1.length = 3) : Sparse P R := by
  intro r m
  have l := t _ m
  obtain ⟨i,d,rfl⟩ := List.mem_iff_getElem.mp m
  have e : RowAt (P.length+i+1) R[i] := by
    have f := w.rows (P.length+i) (by simp [d])
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at f
    exact f
  by_contra! a
  have p := e.step_pos
  have h := List.filter_sublist.eq_of_length_le (show R[i].1.length ≤
    (R[i].1.filter (fun j => j < P.length+2)).length by omega)
  have g := e.next
  unfold fromEnd at g
  rw [List.getD_eq_getElem _ _ (by omega)] at g
  have k := of_decide_eq_true (List.filter_eq_self.mp h _ (List.getElem_mem (by omega :
    R[i].1.length-1 < R[i].1.length)))
  omega

theorem Counter.tail_rejected (w : Valid (Counter.tape ++ R)) (q : Sparse Counter.tape R)
    (e : pool (Counter.tape ++ R) n ≠ []) : simultaneous (Counter.tape ++ R) n = false :=
  q.reject Counter.valid w (Counter.local_rejected (pool_prefix e Counter.valid
    (List.prefix_append ..)))

theorem Counter.tail_no_least (H : Leveled) (q : Sparse Counter.tape R) :
    ¬ ∃ xs, Least (Counter.tape ++ R) xs := by
  rintro ⟨xs,h⟩
  exact Counter.no_least H ⟨_,q.least H Counter.valid h⟩

theorem Counter.triple_tail (H : Leveled) (w : Valid (Counter.tape ++ R))
    (t : ∀ r ∈ R, r.1.length = 3) : ¬ ∃ xs, Least (Counter.tape ++ R) xs :=
  Counter.tail_no_least H (sparse_triples w t)

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Sparse.low_eq
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Sparse.reject
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Sparse.least
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.tail_rejected
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.triple_tail
