import LogicUnity.CrossRepo.RawCompletionNormal

/-! Complete the literal copy in descending order.
Each earlier insertion preserves readiness of every
already processed later row, including its old
predecessor reads. -/
namespace LogicUnity.CrossRepo.RawStableSweep

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy RawCompletionLocality
open LogicUnity.CrossRepo.RawCompletionNormal RawSpineCompletion RawPersistentPrefix

theorem full_length {P : Pat} {i : ℕ} (atI : i<P.length) :
    let r := P[i]
    let T := inserted P (gapLo r) (gapHi r)
    (fullcomp P (i+1)).length=P.length+T.length := by
  intro r T
  have shape : fullcomp P (i+1)=comp P (i+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem atI]
    rfl
  by_cases z : T=[]
  · rw [shape,z]
    simp [comp]
  · let S := T.insertionSort (·≤·)
    have perm : S.length=T.length := (List.perm_insertionSort ..).length_eq
    rw [shape,splice_relation i (List.getElem?_eq_getElem atI) z]
    change (splice P i r S).length=P.length+T.length
    simp only [splice,List.length_append,List.length_take,Nat.min_eq_left atI.le,comp_block_length,
      List.length_map,List.length_drop,perm]
    omega

theorem later_gaps {i h j : ℕ} {r : Row×ℕ} (v : RowAt j r) :
    let f := sh (i+2) h
    gapLo (laterRow (i+1) h r)=f (gapLo r) ∧
    gapHi (laterRow (i+1) h r)=f (gapHi r) := by
  intro f
  have sx := v.step_fits
  unfold laterRow gapLo gapHi
  rw [bump_eq,map_getD _ _ (by simp only; omega),map_getD _ _ (by simp only; omega)]
  exact ⟨rfl,rfl⟩

theorem stays_ready {P : Pat} (v : Valid P) {i j : ℕ} (atI : i<P.length)
    (ij : i<j) (live : j<P.length) (awake : suitable P[i].1=true) (old : ReadyAt P j) :
    let r := P[i]
    let T := inserted P (gapLo r) (gapHi r)
    ReadyAt (fullcomp P (i+1)) (j+T.length) := by
  intro r T
  have shape : fullcomp P (i+1)=comp P (i+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem atI]
    rfl
  by_cases z : T=[]
  · rw [shape,z]
    simpa [comp] using old
  let S := T.insertionSort (·≤·)
  let Q := splice P i r S
  let f := sh (i+2) S.length
  have perm : S.length=T.length := (List.perm_insertionSort ..).length_eq
  have pos : S≠[] := by intro e; apply z; exact List.length_eq_zero_iff.mp (perm.symm.trans (List.length_eq_zero_iff.mpr e))
  have showQ : fullcomp P (i+1)=Q := by
    rw [shape,splice_relation i (List.getElem?_eq_getElem atI) z]
  rw [showQ,←perm]
  unfold ReadyAt at old ⊢
  let s := P[j]
  have atNew : Q.getD (j+S.length) ([],0)=laterRow (i+1) S.length s := by
    rw [get_splice_later ij live,List.getD_eq_getElem _ _ live]
  rw [atNew]
  change suitable (laterRow (i+1) S.length s).1=true → Triv Q (laterRow (i+1) S.length s)
  intro suit
  have fit : suitable s.1=true := by simpa only [laterRow,suitable,List.length_map] using suit
  rw [List.getD_eq_getElem _ _ live] at old
  have triv : Triv P s := old fit
  have natRow : RowAt (j+1) s := v.rows _ live
  have ⟨lo,hi,_,_⟩ := gap_bounds natRow fit
  have bound : gapHi s≤P.length := by omega
  have stop := (triv_iff_predecessor v lo bound).mp triv
  have oldRow := v.rows i atI
  have sBound : gapHi r < i+1 := (gap_bounds oldRow awake).2.1
  have pair := inserted_sort v (lo:=gapLo r) (hi:=gapHi r)
    (show gapHi r≤P.length by omega)
  have tr := predecessor_splice v atI awake pos pair.1 pair.2 (gapHi s) (by omega) bound
  change predecessor Q (f (gapHi s))=f (predecessor P (gapHi s)) at tr
  have gaps := later_gaps (i:=i) (h:=S.length) natRow
  apply triv_of_predecessor
  · rw [gaps.1,gaps.2]
    exact shift_mono _ _ lo
  · rw [gaps.1,gaps.2,tr]
    exact (shift_mono _ _).monotone stop

theorem ready_after {P : Pat} (v : Valid P) {i : ℕ} (fit : i<P.length)
    (awake : suitable P[i].1=true) (high : ReadyTail P (i+1)) :
    ReadyTail (fullcomp P (i+1)) i := by
  let r := P[i]
  let T := inserted P (gapLo r) (gapHi r)
  intro j lower upper
  by_cases near : j ≤ i+T.length
  · exact complete_family v fit awake lower near
  · have lg := full_length (P:=P) fit
    change (fullcomp P (i+1)).length=P.length+T.length at lg
    let k := j-T.length
    have highK : i+1≤k := by dsimp [k]; omega
    have kP : k<P.length := by dsimp [k]; omega
    have go := stays_ready v (i:=i) (j:=k) fit (by omega) kP awake (high k highK kP)
    change ReadyAt (fullcomp P (i+1)) (k+T.length) at go
    simpa only [show k+T.length=j by dsimp [k]; omega] using go

def schedule (C : Pat) (k : ℕ) : List ℕ :=
  (List.range k).reverse.filter (fun i=>suitable (C.getD i ([],0)).1)

theorem schedule_succ (C : Pat) (k : ℕ) :
    schedule C (k+1)=(if suitable (C.getD k ([],0)).1 then [k] else [])++schedule C k := by
  simp only [schedule,List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.filter_cons]
  split <;> rfl

theorem sweep_ready (C : Pat) :
    ∀ k {P : Pat},Valid P→k≤P.length→C.take k=P.take k→ReadyTail P k→
      ReadyTail ((schedule C k).foldl (fun X i=>fullcomp X (i+1)) P) 0 := by
  intro k
  induction k with
  | zero => intro P v fit keep tail; simpa only [schedule,List.range_zero,List.reverse_nil,List.filter_nil,List.foldl_nil] using tail
  | succ k ih =>
    intro P v fit keep tail
    have f : k<P.length := by omega
    have loc := lookup_same keep (Nat.lt_succ_self k)
    have eq : C.getD k ([],0)=P[k] := by
      rw [List.getD_eq_getElem?_getD,loc,List.getElem?_eq_getElem f]
      rfl
    rw [schedule_succ,eq]
    by_cases awake : suitable P[k].1=true
    · simp only [awake,if_true,List.singleton_append,List.foldl_cons]
      obtain ⟨w,prior,len⟩ := fullcomp_post v f awake
      have old : P.take k=(fullcomp P (k+1)).take k := by
        simpa only [List.take_take,min_self] using prefix_take (k:=k) prior (by simp [List.length_take,f.le])
      exact ih w (f.le.trans len) ((take_eq keep (Nat.le_succ _)).trans old) (ready_after v f awake tail)
    · have shut : suitable P[k].1=false := Bool.eq_false_iff.mpr awake
      simp only [shut,if_false,List.nil_append]
      apply ih v f.le (take_eq keep (Nat.le_succ _))
      intro j kj jP
      rcases eq_or_lt_of_le kj with rfl|early
      · unfold ReadyAt
        simp only [List.getD_eq_getElem _ _ f,shut,Bool.false_eq_true,false_implies]
      · exact tail _ early jP

theorem to_stable {P : Pat} (v : Valid P) (ready : ReadyTail P 0) : Stable P := by
  intro D r mem suit
  obtain ⟨j,h,eq⟩ := List.getElem_of_mem mem
  have awake := ready j (Nat.zero_le _) h
  unfold ReadyAt at awake
  rw [List.getD_eq_getElem _ _ h,eq] at awake
  have keep : P.take P.length=(P++D).take P.length := prefix_take (List.prefix_append ..) le_rfl
  have atJ := v.rows j h
  rw [eq] at atJ
  have fits : gapHi r≤P.length := by have := (gap_bounds atJ suit).2.1; omega
  exact (triv_same keep v le_rfl fits).mp (awake suit)

theorem M_stabilizes {P Q : Pat} (v : Valid P) (h : M P=some Q) : Stable Q := by
  have vq := M_valid v h
  unfold M at h
  obtain ⟨C,copy,rfl⟩ := Option.map_eq_some_iff.mp h
  exact to_stable vq (sweep_ready C C.length (copied_valid v copy) le_rfl rfl
    (fun j ge lt=>(Nat.not_lt_of_ge ge lt).elim))

end LogicUnity.CrossRepo.RawStableSweep

#print axioms LogicUnity.CrossRepo.RawStableSweep.M_stabilizes
