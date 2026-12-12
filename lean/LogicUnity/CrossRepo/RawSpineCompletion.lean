import LogicUnity.CrossRepo.RawInfiniteDichotomy
import LogicUnity.CrossRepo.RawStableCopy

/-! Whenever a growing path performs arbitrarily late M
steps, its stable infinite spine is also complete. At a
fixed depth the individual right-to-left completions
cannot cancel one another's first width increase. -/
namespace LogicUnity.CrossRepo.RawSpineCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawPersistentPrefix RawStableCopy RawCallOrder

theorem before_same {k : ℕ} {P Q R : Pat} (h : Earlier k P Q) (j : Earlier k Q R)
    (done : P.take k=R.take k) : P.take k=Q.take k := by
  rcases h with e|⟨i,ik,pi,wi⟩
  · exact e
  rcases j with z|⟨l,lk,ql,wl⟩
  · exact done.trans z.symm
  · rcases lt_trichotomy i l with il|rfl|li
    · exact (Nat.ne_of_lt (wi.trans_le (width_eq ql il).le) (width_eq done ik)).elim
    · exact (Nat.ne_of_lt (wi.trans wl) (width_eq done ik)).elim
    · exact (Nat.ne_of_lt ((width_eq pi li).le.trans_lt wl) (width_eq done lk)).elim

theorem lookup_same {P Q : Pat} {i k : ℕ} (same : P.take k=Q.take k) (lt : i<k) :
    P[i]?=Q[i]? := by
  simpa only [List.getElem?_take,if_pos lt] using congrArg (fun X : Pat=>X[i]?) same

theorem preceding_same {P Q : Pat} {x k : ℕ} (same : P.take k=Q.take k)
    (pos : 0<x) (lo : x≤k) : predecessor P x=predecessor Q x := by
  unfold predecessor
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,lookup_same same (by omega : x-1<k)]

theorem chain_same {P Q : Pat} {k : ℕ} (same : P.take k=Q.take k)
    (valid : Valid P) (room : k≤P.length) (lo : ℕ) :
    ∀ n x,x≤k→chainXs P lo n x=chainXs Q lo n x
  | 0,_,_ => rfl
  | n+1,x,h => by
    by_cases loX : lo<x
    · have e := preceding_same same (by omega : 0<x) h
      have down := predecessor_lt valid (by omega : 0<x) (h.trans room)
      simp only [chainXs,if_pos loX]
      change x::chainXs P lo n (predecessor P x)=x::chainXs Q lo n (predecessor Q x)
      rw [←e,chain_same same valid room lo n _ (down.le.trans h)]
    · simp [chainXs,loX]

theorem triv_same {P Q : Pat} {k : ℕ} {r : Row×ℕ}
    (same : P.take k=Q.take k) (v : Valid P) (room : k≤P.length) (bound : gapHi r≤k) :
    Triv P r ↔ Triv Q r := by
  change inserted P (gapLo r) (gapHi r)=[] ↔ inserted Q (gapLo r) (gapHi r)=[]
  unfold inserted
  rw [chain_same same v room _ _ _ bound]

/-- If there is an insertion at the indexed row, its first
replacement has greater width. No validity assumption on
the surrounding tape is needed for this local fact. -/
theorem first_insertion_grows {P : Pat} {i : ℕ} {r : Row×ℕ}
    (place : P[i]?=some r) {T : Row} (nonempty : T≠[]) :
    rowWidth P i<rowWidth (comp P (i+1) T) i := by
  let E := T.insertionSort (·≤·)
  have el : E.length=T.length := (List.perm_insertionSort ..).length_eq
  have more : 0<E.length := by rw [el]; exact List.length_pos_of_ne_nil nonempty
  let C := compBlock r (i+1) E
  let D := (P.drop (i+1)).map (laterRow (i+1) E.length)
  have form : comp P (i+1) T=P.take i++C++D := by
    unfold comp
    rw [if_neg more.ne',Nat.add_sub_cancel,place]
    simp only [C,D,compBlock,completedCore,List.append_assoc]
    rfl
  let z := (completedCore r (E.take 1)++List.range' (i+2) 1,r.2+1)
  have past : i<P.length := (List.getElem?_eq_some_iff.mp place).choose
  have span : (P.take i).length=i := by simp [List.length_take,past.le]
  have fst : C[0]?=some z := by
    unfold C compBlock
    rw [List.getElem?_append_left (by simp [more])]
    simp [z,more,Nat.add_assoc]
  have cp : 0<C.length := (List.getElem?_eq_some_iff.mp fst).choose
  have atZ : (comp P (i+1) T)[i]?=some z := by
    rw [form,List.append_assoc,List.getElem?_append_right (by rw [span]),span,Nat.sub_self,
      List.getElem?_append_left cp,fst]
  simp only [rowWidth,List.getD_eq_getElem?_getD,place,atZ,Option.getD_some]
  have nf : 1≤E.length := more
  simp only [z,completedCore,List.length_append,List.length_take,List.length_dropLast,
    List.length_drop,List.length_range',Nat.min_eq_left nf]
  omega

theorem fixed_completion {P : Pat} {i k : ℕ} {r : Row×ℕ} (place : P[i]?=some r)
    (lt : i<k) (fixed : P.take k=(fullcomp P (i+1)).take k) : Triv P r := by
  unfold fullcomp at fixed
  rw [Nat.add_sub_cancel,place] at fixed
  by_contra incomplete
  have inc := first_insertion_grows place incomplete
  exact Nat.ne_of_lt inc (width_eq fixed lt)

theorem fold_checked {A : Pat} (good : Valid A) {k : ℕ} (big : k≤A.length) :
    ∀ (is : List ℕ) {X : Pat},A.take k=X.take k →
      A.take k=(is.foldl (fun X i=>fullcomp X (i+1)) X).take k →
      ∀ i ∈ is, ∀ {r : Row×ℕ}, i < k → A[i]? = some r → gapHi r ≤ k → Triv A r := by
  intro is
  induction is with
  | nil => simp
  | cons f fs ih =>
    intro X prior final i mem r low atA bound
    let Y := fullcomp X (f+1)
    have hold : X.take k=Y.take k := before_same (full_earlier X f k).1
      (fold_earlier k fs (by
        have len : k≤X.length := by
          have le := congrArg List.length prior
          simp only [List.length_take,Nat.min_eq_left big] at le
          omega
        exact len.trans (full_earlier X f k).2)) (prior.symm.trans final)
    rcases List.mem_cons.mp mem with rfl|later
    · have atX := (lookup_same prior low).symm.trans atA
      exact (triv_same prior good big bound).mpr (fixed_completion atX low hold)
    · exact ih (prior.trans hold) final i later low atA bound

theorem M_fixed_is_stable {P Q : Pat} {k : ℕ} (v : Valid P) (long : k<P.length)
    (step : M P=some Q) (fixed : P.take k=Q.take k) :
    Stable (P.take k) := by
  unfold M at step
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp step
  have len : k≤P.dropLast.length := by rw [List.length_dropLast]; omega
  have hold : P.take k=C.take k := (prefix_take (List.dropLast_prefix P) len).symm.trans
    (prefix_take (copied_preserves cp) len)
  have more : k≤C.length := len.trans (copied_preserves cp).length_le
  let is := (List.range C.length).reverse.filter (fun i=>suitable (C.getD i ([],0)).1)
  intro D r mem suit
  obtain ⟨i,small,eq⟩ := List.getElem_of_mem mem
  have lo : i<k := by simp only [List.length_take,Nat.min_eq_left long.le] at small; exact small
  have here : i<P.length := lo.trans long
  rw [List.getElem_take] at eq
  have row := v.rows i here
  rw [eq] at row
  have hi : gapHi r ≤ k := by
    have bound := (gap_bounds row suit).2.1
    omega
  have pos : P[i]?=some r := (List.getElem?_eq_getElem here).trans (congrArg some eq)
  have atC : C[i]?=some r := (lookup_same hold lo).symm.trans pos
  have mentioned : i∈is := by
    refine List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr (lo.trans_le more)),?_⟩
    simpa only [List.getD_eq_getElem?_getD,atC,Option.getD_some] using suit
  have checked := fold_checked v long.le is hold fixed i mentioned lo pos hi
  have out : P.take k=(P.take k++D).take k :=
    by
      have t := prefix_take (k:=k) (List.prefix_append (P.take k) D)
        (by simp [List.length_take,long.le])
      simpa only [List.take_take,min_self] using t
  exact (triv_same out v long.le hi).mp checked

theorem spine_complete (w : ℕ→Pat) (s : ℕ→Row×ℕ) (good : ∀ n,Valid (w n))
    (grows : ∀ k,∃ n,∀ m,n≤m→k<(w m).length)
    (steady : ∀ k,∃ n,∀ m,n≤m→(w m).take k=List.ofFn (fun i : Fin k=>s i))
    (many : ∀ n,∃ m≥n,M (w m)=some (w (m+1))) :
    ∀ k,Stable (List.ofFn (fun i : Fin k=>s i)) := by
  intro k
  obtain ⟨n,wide⟩ := grows k
  obtain ⟨j,keeper⟩ := steady k
  obtain ⟨m,late,mat⟩ := many (max n j)
  have jm : j≤m := (le_max_right ..).trans late
  have fixed := (keeper m jm).trans (keeper (m+1) (jm.trans (Nat.le_succ _))).symm
  exact (keeper m jm) ▸ M_fixed_is_stable (good m) (wide m ((le_max_left ..).trans late)) mat fixed

end LogicUnity.CrossRepo.RawSpineCompletion

#print axioms LogicUnity.CrossRepo.RawSpineCompletion.spine_complete
