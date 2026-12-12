import LogicUnity.CrossRepo.RawValidCallOrder

/-! General I-1: sufficiently long raw patterns cannot
cycle through an earlier fixed prefix. Completion enlarges
the width of its first changed row. Ordinary copies,
positive expansions and deletions leave earlier rows
unchanged. The bookkeeping is in literal row addresses. -/
namespace LogicUnity.CrossRepo.RawPersistentPrefix

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawCallOrder

def rowWidth (P : Pat) (i : ℕ) : ℕ := (P.getD i ([],0)).1.length

/-- On the protected prefix, the first changed row is wider. -/
def Earlier (k : ℕ) (P Q : Pat) : Prop :=
  P.take k=Q.take k ∨
  ∃ i<k,P.take i=Q.take i ∧ rowWidth P i<rowWidth Q i

theorem take_eq {P Q : Pat} {i j : ℕ} (h : P.take j=Q.take j) (le : i≤j) :
    P.take i=Q.take i := by
  simpa only [List.take_take,Nat.min_eq_left le] using congrArg (List.take i) h

theorem width_eq {P Q : Pat} {i j : ℕ} (h : P.take j=Q.take j) (le : i<j) :
    rowWidth P i=rowWidth Q i := by
  have eq := congrArg (fun X : Pat=>X[i]?) h
  simp only [List.getElem?_take,if_pos le] at eq
  simp only [rowWidth,List.getD_eq_getElem?_getD,eq]

theorem Earlier.trans {P Q R : Pat} {k : ℕ} (p : Earlier k P Q) (q : Earlier k Q R) :
    Earlier k P R := by
  rcases p with ep|⟨i,ik,pi,wi⟩ <;> rcases q with eq|⟨j,jk,qj,wj⟩
  · exact .inl (ep.trans eq)
  · exact .inr ⟨j,jk,(take_eq ep jk.le).trans qj,(width_eq ep jk) ▸ wj⟩
  · exact .inr ⟨i,ik,pi.trans (take_eq eq ik.le),(width_eq eq ik) ▸ wi⟩
  · rcases lt_trichotomy i j with ij|rfl|ji
    · exact .inr ⟨i,ik,pi.trans (take_eq qj ij.le),(width_eq qj ij) ▸ wi⟩
    · exact .inr ⟨i,ik,pi.trans qj,wi.trans wj⟩
    · exact .inr ⟨j,jk,(take_eq pi ji.le).trans qj,(width_eq pi ji) ▸ wj⟩

theorem prefix_take {P Q : Pat} (h : P<+:Q) {k : ℕ} (fit : k≤P.length) :
    P.take k=Q.take k := by
  obtain ⟨D,rfl⟩ := h
  exact (List.take_append_of_le_length fit).symm

theorem copied_preserves {P Q : Pat} (run : copied P=some Q) : P.dropLast<+:Q := by
  unfold copied at run
  split at run
  · contradiction
  · cases g : P.getLast? with
    | none => simp [g] at run
    | some r =>
      rcases r with ⟨t,l⟩
      simp only [g,copiedWith] at run
      by_cases bad : t.length<l+2 ∨ fromEnd t (l+2)<1
      · rw [if_pos bad] at run; contradiction
      · rw [if_neg bad] at run
        obtain ⟨D,_,rfl⟩ := Option.map_eq_some_iff.mp run
        exact List.prefix_append ..

theorem iteration_preserves (a : ℕ) :
    ∀ m {P Q : Pat},Eiter a m P=some Q→P<+:Q
  | 0,P,Q,h => by simp only [Eiter,Option.some.injEq] at h; subst Q; exact List.prefix_rfl
  | m+1,P,Q,h => by
    obtain ⟨R,e,r⟩ := Option.bind_eq_some_iff.mp h
    have pos := copied_preserves e
    rw [List.dropLast_concat] at pos
    exact pos.trans (iteration_preserves a m r)

theorem expansion_preserves {P Q : Pat} {m : ℕ} (h : E P m=some Q) :
    P.dropLast<+:Q := by
  unfold E at h
  split at h
  · contradiction
  · exact iteration_preserves _ _ h

theorem completion_earlier (P : Pat) (i k : ℕ) (T : Row) :
    Earlier k P (comp P (i+1) T) := by
  let S := T.insertionSort (· ≤ ·)
  by_cases nz : S.length=0
  · left
    simp only [comp,S,nz,if_pos]
  cases h : P[i]? with
  | none =>
    left
    simpa only [comp,show ¬(T.insertionSort (· ≤ ·)).length=0 from nz,
      if_neg,if_false,Nat.add_sub_cancel,h,le_refl]
  | some r =>
    have ip : i<P.length := (List.getElem?_eq_some_iff.mp h).choose
    let C := compBlock r (i+1) S
    let D := (P.drop (i+1)).map (laterRow (i+1) S.length)
    have eq : comp P (i+1) T=P.take i++C++D := by
      unfold comp
      rw [if_neg nz,Nat.add_sub_cancel,h]
      simp only [C,D,compBlock,completedCore,List.append_assoc]
      rfl
    have p : P.take i<+:comp P (i+1) T := by
      rw [eq]
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    have kept : P.take i=(comp P (i+1) T).take i := by
      have e := prefix_take (k:=i) p (by simp [List.length_take,ip.le])
      simpa only [List.take_take,min_self] using e
    by_cases before : i<k
    · right
      refine ⟨i,before,kept,?_⟩
      let z := (completedCore r (S.take 1)++List.range' (i+2) 1,r.2+1)
      have span : (P.take i).length=i := by simp [List.length_take,ip.le]
      have nz' : 0<S.length := Nat.pos_of_ne_zero nz
      have fst : C[0]?=some z := by
        unfold C compBlock
        rw [List.getElem?_append_left (by simp [nz'])]
        simp [z,nz',Nat.add_assoc]
      have cPos : 0<C.length := (List.getElem?_eq_some_iff.mp fst).choose
      have w : rowWidth (comp P (i+1) T) i=z.1.length := by
        unfold rowWidth
        rw [List.getD_eq_getElem?_getD,eq,List.append_assoc,List.getElem?_append_right (by rw [span]),
          span,Nat.sub_self,List.getElem?_append_left cPos,fst]
        rfl
      rw [w,show rowWidth P i=r.1.length by simp only [rowWidth,List.getD_eq_getElem?_getD,h,Option.getD_some]]
      have nf : 1≤S.length := Nat.pos_of_ne_zero nz
      simp only [z,completedCore,List.length_append,List.length_take,List.length_dropLast,
        List.length_drop,List.length_range',Nat.min_eq_left nf]
      omega
    · left
      exact take_eq kept (by omega)

theorem comp_length_le (P : Pat) (i : ℕ) (T : Row) : P.length≤(comp P (i+1) T).length := by
  let S := T.insertionSort (·≤·)
  by_cases nz : S.length=0
  · simp [comp,S,nz]
  cases h : P[i]? with
  | none =>
    simp only [comp,if_neg (show ¬(T.insertionSort (·≤·)).length=0 from nz),Nat.add_sub_cancel,h,le_refl]
  | some r =>
    have ip : i<P.length := (List.getElem?_eq_some_iff.mp h).choose
    simp only [comp,if_neg (show ¬(T.insertionSort (·≤·)).length=0 from nz),Nat.add_sub_cancel,h,
      List.length_append,List.length_map,List.length_range,List.length_singleton,List.length_take,
      List.length_drop]
    omega

theorem full_earlier (P : Pat) (i k : ℕ) :
    Earlier k P (fullcomp P (i+1)) ∧ P.length≤(fullcomp P (i+1)).length := by
  unfold fullcomp
  rw [Nat.add_sub_cancel]
  cases h : P[i]? with
  | none => exact ⟨.inl rfl,le_rfl⟩
  | some r =>
    exact ⟨completion_earlier P i k _,comp_length_le P i _⟩

theorem fold_earlier (k : ℕ) (is : List ℕ) {P : Pat} (fit : k≤P.length) :
    Earlier k P (is.foldl (fun X i=>fullcomp X (i+1)) P) := by
  induction is generalizing P with
  | nil => exact .inl rfl
  | cons i is ih =>
    obtain ⟨first,long⟩ := full_earlier P i k
    exact first.trans (ih (fit.trans long))

theorem step_earlier {P Q : Pat} {k : ℕ} (wide : k<P.length)
    (go : StepR rawStep Q P) : Earlier k P Q := by
  obtain ⟨m,move⟩ := go
  have x : k≤P.dropLast.length := by rw [List.length_dropLast]; omega
  have saved : P.take k=P.dropLast.take k := (prefix_take (List.dropLast_prefix P) x).symm
  cases cl : case P with
  | zero => simp [rawStep,cl] at move
  | del =>
    obtain ⟨_,h⟩ := by simpa [rawStep,cl] using move
    exact .inl (h ▸ saved)
  | successor =>
    obtain ⟨_,h⟩ := by simpa [rawStep,cl] using move
    exact .inl (h ▸ saved)
  | limit =>
    have h : E P (m+1)=some Q := by simpa [rawStep,cl] using move
    exact .inl (saved.trans (prefix_take (expansion_preserves h) x))
  | M =>
    have h : M P=some Q := (by simpa [rawStep,cl] using move : m=0 ∧ M P=some Q).2
    unfold M at h
    obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp h
    have keep := copied_preserves cp
    exact Earlier.trans (.inl (saved.trans (prefix_take keep x))) (fold_earlier k _ (x.trans keep.length_le))

theorem width_bound {i : ℕ} {r : Row×ℕ} (row : RowAt i r) : r.1.length ≤ i+2 := by
  have grow (j : ℕ) (atJ : j<r.1.length) : j≤r.1[j] := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have prev : j<r.1.length := by omega
      have e := List.pairwise_iff_getElem.mp row.increasing j (j+1) prev atJ (by omega)
      exact Nat.succ_le_of_lt ((ih prev).trans_lt e)
  have l : r.1.length-1<r.1.length := by
    have size := row.nontrivial
    omega
  have a := grow _ l
  have b := row.entry_le (List.getElem_mem l)
  omega

theorem rowWidth_le {P : Pat} (good : Valid P) (i : ℕ) :
    rowWidth P i ≤ i+3 := by
  by_cases inside : i<P.length
  · unfold rowWidth
    rw [List.getD_eq_getElem _ _ inside]
    exact width_bound (good.rows i inside)
  · have h : P.length ≤ i := by omega
    simp [rowWidth,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

theorem along {w : ℕ→Pat} {k n m : ℕ} (le : n≤m)
    (move : ∀ i,StepR rawStep (w (i+1)) (w i))
    (wide : ∀ i, n ≤ i → k < (w i).length) :
    Earlier k (w n) (w m) := by
  induction m,le using Nat.le_induction with
  | base => exact .inl rfl
  | succ m hi ih => exact ih.trans (step_earlier (wide m hi) (move m))

/-- Every prefix which stays strictly below the active
last row eventually becomes literal constant. The
argument is independent of well-foundedness and I3. -/
theorem eventual_take (w : ℕ→Pat) (good : ∀ n,Valid (w n))
    (move : ∀ n,StepR rawStep (w (n+1)) (w n)) (k : ℕ)
    (live : ∃ n,∀ m,n≤m → k<(w m).length) :
    ∃ n,∀ m,n≤m → (w m).take k=(w n).take k := by
  induction k with
  | zero => exact ⟨0,fun _ _=>rfl⟩
  | succ k ih =>
    obtain ⟨L,wide⟩ := live
    obtain ⟨I,fixed⟩ := ih ⟨L,fun m lm=>(Nat.lt_succ_self k).trans (wide m lm)⟩
    let U := max L I
    let S := Set.range (fun j=>rowWidth (w (U+j)) k)
    have hn : S.Nonempty := ⟨_,0,rfl⟩
    have cap : BddAbove S := ⟨k+3,by rintro x ⟨j,rfl⟩; exact rowWidth_le (good _) _⟩
    obtain ⟨j,maxWidth⟩ := Nat.sSup_mem hn cap
    let N := U+j
    have NI : I≤N := by dsimp [N,U]; omega
    have NL : L≤N := by dsimp [N,U]; omega
    refine ⟨N,fun m nm=>?_⟩
    have special : (w N).take k=(w m).take k :=
      (fixed N NI).trans (fixed m (NI.trans nm)).symm
    rcases along nm move (fun m late=>wide m (NL.trans late)) with keep|⟨i,ik,eq,hi⟩
    · exact keep.symm
    · by_cases prev : i<k
      · exact (Nat.ne_of_lt hi (width_eq special prev)).elim
      · have ikEq : i=k := by omega
        subst i
        have mIn : rowWidth (w m) k∈S := by
          refine ⟨m-U,?_⟩
          have before : U≤m := (Nat.le_add_right U j).trans nm
          change rowWidth (w (U+(m-U))) k=rowWidth (w m) k
          rw [show U+(m-U)=m by omega]
        have h := le_csSup cap mIn
        rw [←maxWidth] at h
        exact (Nat.not_lt_of_ge h hi).elim

/-- The growing alternative to an infinitely often short
branch determines one infinite literal spine, not a
sequence of merely isomorphic prefix charts. -/
theorem infinite_spine (w : ℕ→Pat) (good : ∀ n,Valid (w n))
    (move : ∀ n,StepR rawStep (w (n+1)) (w n))
    (grows : ∀ k,∃ n,∀ m,n≤m → k<(w m).length) :
    ∃ spine : ℕ→Row×ℕ,
      (∀ i,RowAt (i+1) (spine i)) ∧
      ∀ k,∃ N,∀ n,N≤n→(w n).take k=List.ofFn (fun i : Fin k=>spine i) := by
  classical
  choose lock stable using fun k=>eventual_take w good move k (grows k)
  choose long wide using grows
  let time (i : ℕ) := max (lock (i+1)) (long (i+1))
  have atI (i : ℕ) : i<(w (time i)).length := by
    have h := wide (i+1) (time i) (le_max_right ..)
    omega
  let spine (i : ℕ) := (w (time i))[i]'(atI i)
  refine ⟨spine,fun i=>(good (time i)).rows i (atI i),?_⟩
  intro k
  let N := max (lock k) (long k)
  refine ⟨N,fun n hn=>?_⟩
  have big : k<(w n).length := wide k n ((le_max_right ..).trans hn)
  apply List.ext_getElem
  · simp [Nat.min_eq_left big.le]
  · intro i ia ib
    have ik : i<k := by simpa using ib
    let t := max n (time i)
    have tk : (w t).take k=(w n).take k := (stable k t
      ((le_max_left ..).trans (hn.trans (le_max_left ..)))).trans
        (stable k n ((le_max_left ..).trans hn)).symm
    have ti : (w t).take (i+1)=(w (time i)).take (i+1) :=
      (stable (i+1) t ((le_max_left ..).trans (le_max_right ..))).trans
        (stable (i+1) (time i) (le_max_left ..)).symm
    have c := (take_eq tk (show i+1≤k by omega)).symm.trans ti
    have idx : i<((w n).take (i+1)).length := by simp [Nat.min_eq_left (show i+1≤(w n).length by omega)]
    have e := List.getElem_of_eq c idx
    simpa only [List.getElem_take,List.getElem_ofFn,spine] using e

end LogicUnity.CrossRepo.RawPersistentPrefix

#print axioms LogicUnity.CrossRepo.RawPersistentPrefix.infinite_spine
