import LogicUnity.CrossRepo.RawMCompletionGrowth

/-! The descending sweep adds exactly the original
cost of its suitable rows, even though their positions
can move in the final tape. -/
namespace LogicUnity.CrossRepo.RawCompletionCost

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawMCompletionGrowth RawBLPWellFormed RawStableSweep
open LogicUnity.CrossRepo.RawCompletionPrefix RawStablePrefixAccess RawPersistentPrefix RawSpineCompletion
open LogicUnity.CrossRepo.RawAncestrySignatures

def rowCost (P : Pat) (i : ℕ) : ℕ :=
  let r := P.getD i ([],0)
  if suitable r.1 then (inserted P (gapLo r) (gapHi r)).length else 0

def total (P : Pat) : ℕ→ℕ
  | 0 => 0
  | i+1 => total P i+rowCost P i

theorem cost_prefix {P Q : Pat} (v : Valid P) (keep : P<+:Q) {i : ℕ} (fit : i< P.length) :
    rowCost Q i=rowCost P i := by
  have inQ := fit.trans_le keep.length_le
  have eq : Q.getD i ([],0)=P[i] := by
    rw [List.getD_eq_getElem _ _ inQ]
    exact (keep.getElem fit).symm
  simp only [rowCost,eq,List.getD_eq_getElem _ _ fit]
  split
  · next awake =>
    have h := (gap_bounds (v.rows i fit) awake).2.1
    rw [←inserted_prefix v keep (show gapHi P[i]≤ P.length by omega)]
  · rfl

theorem shared_cost {C P : Pat} (v : Valid C) (iC : i< C.length) (iP : i< P.length)
    (agree : C.take (i+1)=P.take (i+1)) :
    rowCost C i=rowCost P i := by
  let U := C.take (i+1)
  have len : U.length=i+1 := by simp [U,List.length_take,Nat.min_eq_left iC]
  have c : U<+:C := List.take_prefix ..
  have p : U<+:P := by rw [show U=P.take (i+1) from agree]; exact List.take_prefix ..
  have iu : i< U.length := by omega
  have awakeP : C[i]=P[i] := (c.getElem iu).symm.trans (p.getElem iu)
  by_cases wake : suitable C[i].1=true
  · have j := suitable_after_base v iC wake
    have starts : base<+:U := by
      have h := v.starts.take (i+1)
      rw [List.take_of_length_le (by change 2≤ i+1; omega)] at h
      exact h
    have u := v.prefix starts c
    exact (cost_prefix u c iu).trans (cost_prefix u p iu).symm
  · have off : suitable C[i].1=false := Bool.eq_false_iff.mpr wake
    simp only [rowCost,List.getD_eq_getElem _ _ iC,List.getD_eq_getElem _ _ iP,←awakeP,
      off,Bool.false_eq_true,if_false]

theorem sweep_cost {C : Pat} (vC : Valid C) :
    ∀ k {P : Pat},Valid P→k≤ C.length→k≤ P.length→C.take k=P.take k→
      ((schedule C k).foldl (fun X i=>fullcomp X (i+1)) P).length=P.length+total C k := by
  intro k
  induction k with
  | zero => intro P v fitC fit agree; simp [schedule,total]
  | succ i ih =>
    intro P v fitC fit agree
    have ii : i< P.length := by omega
    have ic : i< C.length := by omega
    have same : C.getD i ([],0)=P[i] := by
      rw [List.getD_eq_getElem _ _ ic]
      have one := lookup_same agree (Nat.lt_succ_self i)
      rwa [List.getElem?_eq_getElem ic,List.getElem?_eq_getElem ii,Option.some.injEq] at one
    have before : C.take i=P.take i := take_eq agree (Nat.le_succ _)
    rw [schedule_succ,same,total,shared_cost vC ic ii agree]
    by_cases awake : suitable P[i].1=true
    · simp only [awake,if_true,List.singleton_append,List.foldl_cons]
      let Q := fullcomp P (i+1)
      have qv := (fullcomp_post v ii awake).1
      have old := fullcomp_keeps_before P i
      have iQ : i≤ Q.length := by have k := old.length_le; simp [List.length_take,ii.le] at k; exact k
      have stay : P.take i=Q.take i := by
        simpa only [List.length_take,Nat.min_eq_left ii.le] using List.prefix_iff_eq_take.mp old
      have join : C.take i=Q.take i := before.trans stay
      have cost : Q.length=P.length+rowCost P i := by
        have len := full_length ii
        simpa only [rowCost,List.getD_eq_getElem _ _ ii,awake,if_true] using len
      change ((schedule C i).foldl (fun X i=>fullcomp X (i+1)) Q).length=_
      rw [ih qv ic.le iQ join,cost]
      omega
    · have no : suitable P[i].1=false := Bool.eq_false_iff.mpr awake
      have dead : rowCost P i=0 := by simp only [rowCost,List.getD_eq_getElem _ _ ii,no,Bool.false_eq_true,if_false]
      rw [dead,Nat.add_zero]
      simpa only [no,Bool.false_eq_true,if_false,List.nil_append] using ih v ic.le ii.le before

theorem stable_no_cost {P Q : Pat} (v : Valid P) (s : Stable P) (keep : P<+:Q)
    {i : ℕ} (fit : i< P.length) : rowCost Q i=0 := by
  rw [cost_prefix v keep fit]
  by_cases wake : suitable P[i].1=true
  · have old := s [] P[i] (List.getElem_mem fit) wake
    simp only [List.append_nil] at old
    change inserted P (gapLo P[i]) (gapHi P[i])=[] at old
    simp only [rowCost,List.getD_eq_getElem _ _ fit,wake,if_true,old,List.length_nil]
  · simp only [rowCost,List.getD_eq_getElem _ _ fit,wake,Bool.false_eq_true,if_false]

theorem copy_cost {k : ℕ} (nz : 0< k) :
    total (copiedTape k) (copiedTape k).length=k := by
  have size : (copiedTape k).length=k+2+k := by simp [copiedTape,roots_len,copiedRows]
  have init (n : ℕ) : n≤ k+2→total (copiedTape k) n=0 := by
    induction n with
    | zero => exact fun _=>rfl
    | succ j ih =>
      intro cap
      rw [total,ih (by omega)]
      have fit : j<(roots k).length := by rw [roots_len]; omega
      change 0+rowCost (roots k++copiedRows k) j=0
      rw [stable_no_cost (roots_valid k) (roots_stable k) (List.prefix_append ..) fit,Nat.zero_add]
  have copies (n : ℕ) : n≤ k→total (copiedTape k) (k+2+n)=n := by
    induction n with
    | zero => exact fun _=>init _ le_rfl
    | succ j ih =>
      intro cap
      obtain ⟨i,fit,eq,awake,z⟩ := (exact_boundary nz).2.2.2 j (by omega)
      subst i
      rw [show k+2+(j+1)=(k+2+j)+1 by omega,total,ih (by omega)]
      simp only [rowCost,List.getD_eq_getElem _ _ fit,awake,if_true,z,List.length_cons,List.length_nil]
  rw [size]
  exact copies k le_rfl

theorem M_cost {P Q : Pat} (v : Valid P) (run : M P=some Q) :
    ∃ C,copied P=some C ∧ Q.length=C.length+total C C.length := by
  unfold M at run
  obtain ⟨C,copy,rfl⟩ := Option.map_eq_some_iff.mp run
  have ok := copied_valid v copy
  exact ⟨C,copy,sweep_cost ok C.length ok le_rfl le_rfl rfl⟩

theorem copied_not_complete {k : ℕ} (nz : 0<k) : ¬Stable (copiedTape k) := by
  intro stable
  obtain ⟨i,inside,eq,awake,z⟩ := (exact_boundary nz).2.2.2 0 nz
  have q := stable_no_cost (copied_valid (source_valid nz) (copies_exact k)) stable
    List.prefix_rfl inside
  simp only [rowCost,List.getD_eq_getElem _ _ inside,awake,if_true,z,List.length_cons,List.length_nil] at q
  omega

theorem M_exact_length {k : ℕ} (nz : 0< k) :
    (M (sourceTape k)).map List.length=some (3*k+2) := by
  have copyV := copied_valid (source_valid nz) (copies_exact k)
  have len : (copiedTape k).length=k+2+k := by simp [copiedTape,roots_len,copiedRows]
  have exactSize := sweep_cost copyV (copiedTape k).length copyV le_rfl le_rfl rfl
  rw [copy_cost nz] at exactSize
  unfold M
  rw [copies_exact,Option.map_some,Option.map_some]
  change some (((schedule (copiedTape k) (copiedTape k).length).foldl
    (fun X i=>fullcomp X (i+1)) (copiedTape k)).length)=_
  rw [exactSize,show (copiedTape k).length+k=3*k+2 by omega]

end LogicUnity.CrossRepo.RawCompletionCost

#print axioms LogicUnity.CrossRepo.RawCompletionCost.sweep_cost
#print axioms LogicUnity.CrossRepo.RawCompletionCost.M_exact_length
