import LogicUnity.CrossRepo.RawBoundaryCore

/-! Completing a permanently protected prefix cannot
change its literal rows. At the first unprotected row
the first completion face can grow in width, but not in
the normalized boundary budget. -/
namespace LogicUnity.CrossRepo.RawBoundaryCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawPersistentPrefix RawSpineCompletion RawBoundaryCore

noncomputable def atBudget (P : Pat) (i : ℕ) := budget (P.getD i ([],0))

theorem atBudget_same {P Q : Pat} {k j : ℕ} (keep : P.take k=Q.take k) (fit : j<k) :
    atBudget P j=atBudget Q j := by
  unfold atBudget
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,lookup_same keep fit]

theorem fullcomp_budget {P : Pat} (v : Valid P) {i j : ℕ} (atI : i<P.length)
    (awake : suitable P[i].1=true)
    (same : P.take j=(fullcomp P (i+1)).take j) :
    atBudget P j=atBudget (fullcomp P (i+1)) j := by
  let r := P[i]
  let T := inserted P (gapLo r) (gapHi r)
  let S := T.insertionSort (·≤·)
  let Q := fullcomp P (i+1)
  have shape : Q=comp P (i+1) T := by
    unfold Q fullcomp T
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem atI]
    rfl
  by_cases nothing : T=[]
  · have pEq : Q=P := by rw [shape,nothing]; simp [comp]
    change atBudget P j=atBudget Q j
    rw [pEq]
  have sLen : S.length=T.length := (List.perm_insertionSort ..).length_eq
  have pos : 0<S.length := by rw [sLen]; exact List.length_pos_of_ne_nil nothing
  rcases lt_trichotomy i j with early|rfl|late
  · have point : P[i]?=some r := List.getElem?_eq_getElem atI
    have step := first_insertion_grows point nothing
    rw [←shape] at step
    exact (Nat.ne_of_lt step (width_eq same early)).elim
  · let C := compBlock r (i+1) S
    let D := (P.drop (i+1)).map (laterRow (i+1) S.length)
    have out : Q=P.take i++C++D := by
      rw [shape,comp,if_neg pos.ne',Nat.add_sub_cancel,List.getElem?_eq_getElem atI]
      simp only [C,D,compBlock,completedCore,List.append_assoc]
      rfl
    obtain ⟨z,Z,e⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp pos)
    let t := (completedCore r [z]++[i+2],r.2+1)
    have first : C[0]?=some t := by
      unfold C compBlock
      rw [List.getElem?_append_left (by simp [pos])]
      simp [t,e,Nat.add_assoc]
    have qp : Q[i]?=some t := by
      have prefixLen : (P.take i).length=i := by simp [List.length_take,atI.le]
      have yes : 0<C.length := (List.getElem?_eq_some_iff.mp first).choose
      rw [out,List.append_assoc,List.getElem?_append_right (by rw [prefixLen]),prefixLen,Nat.sub_self,
        List.getElem?_append_left yes,first]
    have size : i<Q.length := (List.getElem?_eq_some_iff.mp qp).choose
    have fits : Q[i]=t := (List.getElem?_eq_getElem size).symm.trans qp |> Option.some.inj
    have qval := (fullcomp_post v atI awake).1
    have vr : RowAt (i+1) r := v.rows _ atI
    have vt : RowAt (i+1) t := by rw [←fits]; exact qval.rows i size
    have sameCore : core r=core t := by
      have a := completed_core vr awake z
      have b : r.1.length≠2*r.2 := by have h := (suitable_size vr awake).1; omega
      rw [core,if_neg b]
      exact a.symm
    have p : fromEnd r.1 3=fromEnd t.1 3 := by
      rw [←core_third vr,←core_third vt,sameCore]
    have weight : mask r=mask t := by unfold mask; rw [sameCore]
    change atBudget P i=atBudget Q i
    unfold atBudget
    rw [List.getD_eq_getElem _ _ atI,List.getD_eq_getElem _ _ size,fits]
    exact Prod.ext p weight
  · have h := (fullcomp_post v atI awake).2.1
    have e := prefix_take (k:=i) h (by simp [List.length_take,atI.le])
    have keep : P.take i=Q.take i := by simpa only [List.take_take,min_self] using e
    exact atBudget_same keep late

theorem fold_budget (j : ℕ) {P C : Pat} (v : Valid P) (live : j<P.length) :
    ∀ is : List ℕ,List.Pairwise (· > ·) is→
      (∀ k∈is,∃ p : k<P.length,∃ c : k<C.length,P[k]=C[k] ∧ suitable C[k].1=true) →
      P.take j=(is.foldl (fun X i=>fullcomp X (i+1)) P).take j →
      atBudget P j=atBudget (is.foldl (fun X i=>fullcomp X (i+1)) P) j := by
  intro is
  induction is generalizing P with
  | nil => intro _ _ _; rfl
  | cons i is ih =>
    intro order items fixed
    obtain ⟨index,here,matchRow,suit⟩ := items i (List.mem_cons_self ..)
    have awake : suitable P[i].1=true := by rwa [matchRow]
    let Q := fullcomp P (i+1)
    obtain ⟨vq,kept,len⟩ := fullcomp_post v index awake
    have hip : j<Q.length := live.trans_le len
    have frame : P.take j=Q.take j := before_same (full_earlier P i j).1
      (fold_earlier j is hip.le) fixed
    have matchLater : ∀ k∈is,∃ p : k<Q.length,∃ c : k<C.length,Q[k]=C[k] ∧ suitable C[k].1=true := by
      intro k mem
      obtain ⟨pk,ck,eq,kSuit⟩ := items k (List.mem_cons_of_mem _ mem)
      have earlier := (List.pairwise_cons.mp order).1 k mem
      have kl : k<(P.take i).length := by rw [List.length_take]; omega
      have old := kept.getElem kl
      rw [List.getElem_take] at old
      exact ⟨pk.trans_le len,ck,old.symm.trans eq,kSuit⟩
    exact (fullcomp_budget v index awake frame).trans
      (ih vq hip (List.pairwise_cons.mp order).2 matchLater (frame.symm.trans fixed))

end LogicUnity.CrossRepo.RawBoundaryCompletion

#print axioms LogicUnity.CrossRepo.RawBoundaryCompletion.fold_budget
