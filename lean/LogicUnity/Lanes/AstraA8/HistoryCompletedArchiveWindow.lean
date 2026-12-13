import LogicUnity.Lanes.AstraA8.HistoryArchiveCutThreshold
import LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptLedger
import LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefix

/-! Exact low-field projection of an archive query
between *packet boundaries*. A repeated old field
is counted in each window where it actually occurs;
one cannot subtract sets of fields of two prefixes. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {H B T C D : Pat} {i x : ℕ}

/-- The left writers only move owners and later
addresses in the tail. They never add an occurrence
of an older field to the tail itself. -/
theorem uses_sweep_after_boundary (old : x < i+1) :
    UsesName ((sweep C i B D).drop (sweep C i B []).length) x ↔ UsesName D x := by
  induction B generalizing i with
  | nil => simp [sweep]
  | cons r B ih =>
    have later := ih (i:=i+1) (by omega)
    simp only [sweep,place]
    split
    · simp only [put,List.length_append,List.length_map,List.drop_append]
      rw [show (compBlock r i (names C r)).length+
        (sweep C (i+1) B []).length-(compBlock r i (names C r)).length=
        (sweep C (i+1) B []).length by omega]
      rw [List.drop_eq_nil_of_le (by omega),List.nil_append,←List.map_drop,uses_shift_old old]
      exact later
    simp only [List.length_cons,List.drop_succ_cons]
    exact later

/-- Exact old support in the interval after the
completion of the first segment and through the
end of the next segment, not in the whole suffix. -/
theorem uses_completed_archive_window
    (left : Stable H) (pre : Valid (H++B)) (whole : Valid (H++(B++T)))
    (old : x≤H.length) :
    UsesName ((finish (H++(B++T))).drop (finish (H++B)).length) x ↔
      UsesName T x ∨ ∃ r∈T,suitable r.1=true ∧ x∈names (H++(B++T)) r := by
  let J := H++(B++T)
  have same : ∀ t∈B,suitable t.1=true → names (H++B) t=names J t := by
    intro t m su
    apply names_of_valid_prefix pre _ (List.mem_append_right H m) su
    unfold J
    rw [←List.append_assoc]
    exact List.prefix_append ..
  have equal : sweep (H++B) (H.length+1) B []=sweep J (H.length+1) B [] :=
    sweep_eq_of_local_names same
  rw [finish_block whole left,finish_block pre left,List.length_append,equal]
  change UsesName ((H++sweep J (H.length+1) (B++T) []).drop
    (H.length+(sweep J (H.length+1) B []).length)) x ↔ _
  rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.add_sub_cancel_left,
    sweep_append_at,uses_sweep_after_boundary (by omega)]
  rw [uses_sweep_old (by omega)]
  · simp [J,UsesName]
  intro j hj
  have idx : H.length+B.length+j<J.length := by
    unfold J
    simp only [List.length_append]
    omega
  have row := whole.rows (H.length+B.length+j) idx
  have eqRow : (H++(B++T))[H.length+B.length+j]'idx=T[j] := by
    rw [List.getElem_append_right (by omega)]
    simp only [show H.length+B.length+j-H.length=B.length+j by omega]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
  rw [eqRow] at row
  convert row using 1; omega

/-- Future packets are not inspected. Restrict the
read to full packet boundaries in an arbitrary
larger completed tape; only the old fields and
actual insertion routes of the middle interval
can contribute. -/
theorem uses_completed_archive_window_in_larger
    (left : Stable H) (pre : Valid (H++B)) (mid : Valid (H++(B++T)))
    (whole : Valid ((H++(B++T))++C)) (old : x≤H.length) :
    UsesName (((finish ((H++(B++T))++C)).drop (finish (H++B)).length).take
      ((finish (H++(B++T))).length-(finish (H++B)).length)) x ↔
      UsesName T x ∨ ∃ r∈T,suitable r.1=true ∧ x∈names (H++(B++T)) r := by
  have qm : Stable H := left
  have v : Valid ((H++(B++T))++C) := whole
  have midPre := finish_prefix_of_stable_head (T:=C) qm mid v
  have shiftTake (L : Pat) (a b : ℕ) :
      (L.drop a).take (b-a)=(L.take b).drop a := by
    rw [List.drop_take]
  rw [shiftTake,←List.prefix_iff_eq_take.mp midPre]
  exact uses_completed_archive_window left pre mid old

/-- At full packet boundaries, the dormant archive
guard depends exactly on the old original fields
and routed insertions of the middle writers. -/
theorem archiveDormantGuard_finish_window
    {Δ : List ℕ} {L : Finset ℕ} {b : ℕ} {r : R}
    (st : Stable H) (pre : Valid (H++B)) (mid : Valid (H++(B++T)))
    (full : Valid ((H++(B++T))++C)) (head : hd r≤H.length+1)
    (lo : cutLo r=(finish (H++B)).length+1)
    (hi : cutHi r=(finish (H++(B++T))).length+1) :
    Unbounded.archiveDormantGuard Δ L b (finish ((H++(B++T))++C)) r=true ↔
      ¬∃ x,Unbounded.dormantBelow Δ L b x ∧ x<hd r ∧
        (UsesName T x ∨ ∃ s∈T,suitable s.1=true ∧ x∈names (H++(B++T)) s) := by
  rw [Unbounded.archiveDormantGuard_iff]
  apply Iff.not
  have span : spanRows (finish ((H++(B++T))++C)) r=
    ((finish ((H++(B++T))++C)).drop (finish (H++B)).length).take
      ((finish (H++(B++T))).length-(finish (H++B)).length) := by
    simp only [spanRows,lo,hi,Nat.add_sub_cancel,Nat.add_sub_add_right]
  constructor
  · rintro ⟨s,mem,x,occurs,dorm,lt⟩
    have used : UsesName (spanRows (finish ((H++(B++T))++C)) r) x := ⟨s,mem,occurs⟩
    rw [span] at used
    exact ⟨x,dorm,lt,(uses_completed_archive_window_in_larger st pre mid full (by omega)).mp used⟩
  · rintro ⟨x,dorm,lt,support⟩
    have used := (uses_completed_archive_window_in_larger st pre mid full (by omega)).mpr support
    rw [←span] at used
    obtain ⟨s,mem,occurs⟩ := used
    exact ⟨s,mem,x,occurs,dorm,lt⟩

#print axioms uses_sweep_after_boundary
#print axioms uses_completed_archive_window
#print axioms uses_completed_archive_window_in_larger
#print axioms archiveDormantGuard_finish_window
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
