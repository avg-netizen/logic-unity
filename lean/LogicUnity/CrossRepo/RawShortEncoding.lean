import LogicUnity.CrossRepo.RawShortWords
import LogicUnity.CrossRepo.RawPairEncoding

/-! The two-letter word calculus of `RawShortWords` is the literal raw
calculus on the patterns all of whose rows have at most four entries.
Such a pattern has only rows `(a, i, i+1)/1` and `(b, a, i, i+1)/1`, the
two base rows included, so it is the pattern of a word. Above the base
each raw call on the pattern of an allowed word is the pattern of the
word call; no completion occurs because no row is suitable. Every valid
pattern with rows of at most four entries is therefore ranked. -/
namespace LogicUnity.CrossRepo.RawShortEncoding

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawReplicaSweep
open LogicUnity.CrossRepo.RawNodeProjection RawMacroLeaves RawTransientClosure
open LogicUnity.CrossRepo.RawCallOrder (rawStep)
open LogicUnity.CrossRepo.RawPairWords (att)
open LogicUnity.CrossRepo.RawPairEncoding (optMap_none apEntry_pair_keep apEntry_pair_none ap_pair)
open LogicUnity.CrossRepo.RawShortWords

/-- The row of a letter at index `i`. -/
def rowOf : L→ℕ→Row×ℕ
  | .tri a,i => ([a,i,i+1],1)
  | .quad b a,i => ([b,a,i,i+1],1)

def rows : ℕ→Word→Pat
  | _,[] => []
  | n,l::s => rowOf l n::rows (n+1) s

/-- The pattern of a word. The base rows are the letters `tri 0`, `quad 0 1`. -/
def encode (w : Word) : Pat := rows 1 w

/-- A letter that may stand at address `n`. -/
def AllowedL (n : ℕ) : L→Prop
  | .tri a => a<n
  | .quad b a => b<a ∧ a<n

instance (n : ℕ) (l : L) : Decidable (AllowedL n l) := by
  cases l <;> unfold AllowedL <;> infer_instance

def Allowed (w : Word) : Prop := ∀ j (fit : j<w.length),AllowedL (j+1) w[j]

instance (w : Word) : Decidable (Allowed w) := by
  unfold Allowed; infer_instance

/-! ## Rows of a word -/

theorem rows_len (n : ℕ) (w : Word) : (rows n w).length=w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons x w ih => simp [rows,ih]

theorem rows_append (n : ℕ) (u v : Word) :
    rows n (u++v)=rows n u++rows (n+u.length) v := by
  induction u generalizing n with
  | nil => simp [rows]
  | cons x u ih =>
    simp only [List.cons_append,rows,List.length_cons,ih,List.cons.injEq,true_and]
    rw [show n+1+u.length=n+(u.length+1) by omega]

theorem rows_entry {n : ℕ} {w : Word} {j : ℕ} (fit : j<w.length) :
    (rows n w)[j]'(by simpa only [rows_len] using fit)=rowOf w[j] (n+j) := by
  induction w generalizing n j with
  | nil => simp at fit
  | cons x w ih =>
    cases j with
    | zero => simp [rows]
    | succ j =>
      rw [show n+(j+1)=n+1+j by omega]
      exact ih (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using fit)

theorem rows_drop (n k : ℕ) (w : Word) : (rows n w).drop k=rows (n+k) (w.drop k) := by
  induction w generalizing n k with
  | nil => simp [rows]
  | cons x w ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [rows,List.drop_succ_cons,ih]
      rw [show n+1+k=n+(k+1) by omega]

theorem mem_rows {n : ℕ} {w : Word} {r : Row×ℕ} (h : r∈rows n w) :
    ∃ j,∃ fit : j<w.length,r=rowOf w[j] (n+j) := by
  obtain ⟨j,fit,eq⟩ := List.getElem_of_mem h
  have fit' : j<w.length := by simpa only [rows_len] using fit
  exact ⟨j,fit',by rw [←eq,rows_entry fit']⟩

theorem rows_mem {n : ℕ} {w : Word} {l : L} (h : l∈w) : ∃ j,rowOf l (n+j)∈rows n w := by
  obtain ⟨j,fit,eq⟩ := List.getElem_of_mem h
  refine ⟨j,?_⟩
  rw [←eq,←rows_entry fit]
  exact List.getElem_mem _

theorem mapRow_rowOf {a j d : ℕ} (aj : a≤ j) (l : L) :
    mapRow (sh a d) (rowOf l j)=rowOf (ren (sh a d) l) (j+d) := by
  have h3 : sh a d j=j+d := if_neg (by omega)
  have h4 : sh a d (j+1)=j+d+1 := by unfold sh; rw [if_neg (by omega)]; omega
  cases l <;> simp [mapRow,rowOf,ren,h3,h4]

theorem rows_map {a j d : ℕ} (aj : a≤ j) (w : Word) :
    (rows j w).map (mapRow (sh a d))=rows (j+d) (w.map (ren (sh a d))) := by
  induction w generalizing j with
  | nil => rfl
  | cons l w ih =>
    simp only [rows,List.map_cons,mapRow_rowOf aj,ih (by omega : a≤ j+1)]
    rw [show j+1+d=j+d+1 by omega]

theorem att_rowOf {b a d i : ℕ} (ba : b<a) (ai : a≤ i) (l : L) :
    mapRow (att b a d) (rowOf l i)=rowOf (ren (att b a d) l) (i+d) := by
  have h3 : att b a d i=i+d := by unfold att; rw [if_neg (by omega),if_neg (by omega)]
  have h4 : att b a d (i+1)=i+d+1 := by
    unfold att; rw [if_neg (by omega),if_neg (by omega)]; omega
  cases l <;> simp [mapRow,rowOf,ren,h3,h4]

theorem rows_att {b a d i : ℕ} (ba : b<a) (ai : a≤ i) (w : Word) :
    (rows i w).map (mapRow (att b a d))=rows (i+d) (w.map (ren (att b a d))) := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    simp only [rows,List.map_cons,att_rowOf ba ai,ih (by omega : a≤ i+1)]
    rw [show i+1+d=i+d+1 by omega]

/-! ## The pattern of a word -/

theorem encode_len (w : Word) : (encode w).length=w.length := rows_len 1 w

theorem encode_snoc (w : Word) (l : L) :
    encode (w++[l])=encode w++[rowOf l (w.length+1)] := by
  simp only [encode,rows_append,rows,Nat.add_comm 1]

theorem encode_row {w : Word} {j : ℕ} (fit : j<w.length) :
    (encode w)[j]'(by rw [encode_len]; exact fit)=rowOf w[j] (j+1) := by
  have row := rows_entry (n:=1) fit
  rw [Nat.add_comm 1 j] at row
  exact row

theorem rowOf_rowAt {n : ℕ} {l : L} (ok : AllowedL n l) : RowAt n (rowOf l n) := by
  cases l with
  | tri a =>
    have an : a<n := ok
    refine ⟨?_,by simp [rowOf],by simp [rowOf,fromEnd],by simp [rowOf,fromEnd],?_⟩
    · simp [rowOf,Increasing,List.pairwise_cons]
      omega
    · simp [rowOf,StepAllowed]
  | quad b a =>
    obtain ⟨ba,an⟩ : b<a ∧ a<n := ok
    refine ⟨?_,by simp [rowOf],by simp [rowOf,fromEnd],by simp [rowOf,fromEnd],?_⟩
    · simp [rowOf,Increasing,List.pairwise_cons]
      omega
    · simp [rowOf,StepAllowed]

/-- The pattern of an allowed word that starts with the two base letters is valid. -/
theorem encode_valid {w : Word} (ok : Allowed w) (pre : [.tri 0,.quad 0 1]<+:w) :
    Valid (encode w) := by
  refine ⟨?_,?_⟩
  · obtain ⟨t,rfl⟩ := pre
    exact ⟨rows 3 t,rfl⟩
  · intro i fit
    have fitI : i<w.length := by rwa [encode_len] at fit
    have row := rowOf_rowAt (ok i fitI)
    rwa [←encode_row fitI] at row

theorem allowed_good {w : Word} (ok : Allowed w) : Good w := by
  intro l hl
  obtain ⟨j,fit,eq⟩ := List.getElem_of_mem hl
  have h := ok j fit
  rw [eq] at h
  cases l with
  | tri a => trivial
  | quad b a => exact h.1

theorem allowed_of_valid {w : Word} (v : Valid (encode w)) : Allowed w := by
  intro j fit
  have r := v.rows j (by rw [encode_len]; exact fit)
  rw [encode_row fit] at r
  have inc := r.increasing
  revert inc
  generalize w[j]=l
  intro inc
  cases l with
  | tri a =>
    simp [rowOf,Increasing,List.pairwise_cons] at inc
    change a<j+1
    omega
  | quad b a =>
    simp [rowOf,Increasing,List.pairwise_cons] at inc
    change b<a ∧ a<j+1
    omega

theorem prefix_of_valid {w : Word} (v : Valid (encode w)) : [.tri 0,.quad 0 1]<+:w := by
  obtain ⟨t,e⟩ := v.starts
  have len := congrArg List.length e
  rw [encode_len] at len
  simp only [List.length_append,show base.length=2 from rfl] at len
  rcases w with _|⟨x,_|⟨y,s⟩⟩
  · simp only [List.length_nil] at len
    omega
  · simp only [List.length_cons,List.length_nil] at len
    omega
  · refine ⟨s,?_⟩
    have ex : rowOf x 1=([0,1,2],1) := by
      have := congrArg (fun l : Pat=>l[0]?) e
      simpa [encode,rows,base] using this.symm
    have ey : rowOf y 2=([0,1,2,3],1) := by
      have := congrArg (fun l : Pat=>l[1]?) e
      simpa [encode,rows,base] using this.symm
    have hx : x=.tri 0 := by
      cases x <;> simp [rowOf] at ex
      rw [ex]
    have hy : y=.quad 0 1 := by
      cases y <;> simp [rowOf] at ey
      rw [ey.1,ey.2]
    rw [hx,hy]
    rfl

/-- The valid patterns of words are those of the allowed words over the base letters. -/
theorem valid_iff {w : Word} :
    Valid (encode w) ↔ Allowed w ∧ [.tri 0,.quad 0 1]<+:w :=
  ⟨fun v=>⟨allowed_of_valid v,prefix_of_valid v⟩,fun h=>encode_valid h.1 h.2⟩

theorem allowed_prefix {W : Word} {l : L} (ok : Allowed (W++[l])) : Allowed W := by
  intro j fit
  have := ok j (by simp only [List.length_append,List.length_singleton]; omega)
  rwa [List.getElem_append_left fit] at this

theorem allowed_last {W : Word} {l : L} (ok : Allowed (W++[l])) : AllowedL (W.length+1) l := by
  have := ok W.length (by simp)
  simpa using this

theorem allowed_names {w : Word} (ok : Allowed w) : ∀ l∈w,∀ x∈names l,x≤ w.length := by
  intro l hl x hx
  obtain ⟨j,fit,eq⟩ := List.getElem_of_mem hl
  have h := ok j fit
  rw [eq] at h
  cases l with
  | tri a =>
    have an : a<j+1 := h
    simp only [names,List.mem_singleton] at hx
    omega
  | quad b a =>
    obtain ⟨ba,an⟩ : b<a ∧ a<j+1 := h
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

/-! ## The copies made by the two rows -/

theorem rowOf_bound {n i : ℕ} {l : L} (lt : i<n) (bound : ∀ x∈names l,x≤ n) :
    ∀ x∈(rowOf l i).1,x≤ n := by
  intro x hx
  cases l with
  | tri a =>
    have := bound a (by simp [names])
    simp only [rowOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  | quad b a =>
    have := bound b (by simp [names])
    have := bound a (by simp [names])
    simp only [rowOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

theorem rowOf_clear {b a i : ℕ} {l : L} (ai : a≤ i)
    (cl : ∀ x∈names l,x≤ b ∨ a≤ x) : ∀ x∈(rowOf l i).1,x≤ b ∨ a≤ x := by
  intro x hx
  cases l with
  | tri p =>
    have := cl p (by simp [names])
    simp only [rowOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  | quad b' a' =>
    have := cl b' (by simp [names])
    have := cl a' (by simp [names])
    simp only [rowOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

theorem names_row {l : L} {x : ℕ} (i : ℕ) (hx : x∈names l) : x∈(rowOf l i).1 := by
  cases l with
  | tri p =>
    simp only [names,List.mem_singleton] at hx
    simp [rowOf,hx]
  | quad b a =>
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [rowOf]

/-- The rows copied by a terminal with lower cut `a`. -/
theorem span_rows {W : Word} {a : ℕ} (a0 : 0<a) (an : a<W.length+1) (t : Row×ℕ) :
    ((encode W++[t]).drop (a-1)).take (W.length+1-a)=rows a (W.drop (a-1)) := by
  rw [List.drop_append_of_le_length (by rw [encode_len]; omega),
    List.take_append_of_le_length (by rw [List.length_drop,encode_len]; omega),
    List.take_of_length_le (by rw [List.length_drop,encode_len]; omega)]
  unfold encode
  rw [rows_drop,show 1+(a-1)=a by omega]

/-- A three-entry row copies its interval by one shift, letter by letter. -/
theorem copy_tri {a n : ℕ} (a0 : 0<a) (an : a≤ n) (S : Word) (i : ℕ) (ai : a≤ i)
    (fit : i+S.length≤ n) (bound : ∀ l∈S,∀ x∈names l,x≤ n) :
    optMap (fun r : Row×ℕ=>(ap r.1 [a,n,n+1] 1).map (fun s=>(s,r.2))) (rows i S)=
      some (rows (i+(n-a)) (S.map (ren (sh a (n-a))))) := by
  obtain ⟨d,rfl⟩ : ∃ d,n=a+d := ⟨n-a,by omega⟩
  rw [Nat.add_sub_cancel_left,←rows_map ai]
  apply optMap_eq_map
  intro r hr
  obtain ⟨j,fitJ,rfl⟩ := mem_rows hr
  have mem : S[j]∈S := List.getElem_mem fitJ
  rw [ap_shift a0 (rowOf_bound (i:=i+j) (by omega) (bound _ mem))]
  rfl

theorem copied_tri {W : Word} {a : ℕ} (a0 : 0<a) (an : a<W.length+1) (big : 2≤ W.length) :
    copied (encode W++[([a,W.length+1,W.length+1+1],1)])=
      (optMap (fun r : Row×ℕ=>(ap r.1 [a,W.length+1,W.length+1+1] 1).map (fun s=>(s,r.2)))
        (rows a (W.drop (a-1)))).map (encode W++·) := by
  have zl : (encode W).length≠1 := by rw [encode_len]; omega
  have e1 : fromEnd [a,W.length+1,W.length+1+1] (1+2)=a := rfl
  have e2 : fromEnd [a,W.length+1,W.length+1+1] (1+1)=W.length+1 := rfl
  rw [copied_concat zl]
  unfold copiedWith
  rw [e1,e2,if_neg (by
    rintro (h|h)
    · simp at h
    · omega),List.dropLast_concat,span_rows a0 an]

/-- A terminal `tri 0` is not copyable. -/
theorem copied_tri_zero {W : Word} (big : 2≤ W.length) :
    copied (encode W++[([0,W.length+1,W.length+1+1],1)])=none := by
  have zl : (encode W).length≠1 := by rw [encode_len]; omega
  have e1 : fromEnd [0,W.length+1,W.length+1+1] (1+2)=0 := rfl
  rw [copied_concat zl]
  unfold copiedWith
  rw [e1,if_pos (Or.inr Nat.zero_lt_one)]

/-- A clear interval is copied letter by letter. -/
theorem copy_clear {b a n : ℕ} (ba : b<a) (an : a<n) (S : Word) (i : ℕ)
    (ai : a≤ i) (fit : i+S.length≤ n) (bound : ∀ l∈S,∀ x∈names l,x≤ n) (cl : Clear b a S) :
    optMap (fun r : Row×ℕ=>(ap r.1 [b,a,n,n+1] 1).map (fun s=>(s,r.2))) (rows i S)=
      some (rows (i+(n-a)) (S.map (ren (att b a (n-a))))) := by
  rw [←rows_att ba ai]
  apply optMap_eq_map
  intro r hr
  obtain ⟨j,fitJ,rfl⟩ := mem_rows hr
  have mem : S[j]∈S := List.getElem_mem fitJ
  have bd := rowOf_bound (i:=i+j) (by omega) (bound _ mem)
  have clr := rowOf_clear (i:=i+j) (by omega) (cl _ mem)
  rw [ap_pair (by omega),optMap_eq_map (fun x hx=>apEntry_pair_keep ba an (bd x hx) (clr x hx))]
  rfl

/-- An interval that is not clear is not copyable. -/
theorem copy_blocked {b a n : ℕ} (_ba : b<a) (an : a<n) (S : Word) (i : ℕ)
    (cl : ¬ Clear b a S) :
    optMap (fun r : Row×ℕ=>(ap r.1 [b,a,n,n+1] 1).map (fun s=>(s,r.2))) (rows i S)=none := by
  obtain ⟨l,hl,x,hx,lo,hi⟩ : ∃ l∈S,∃ x∈names l,b<x ∧ x<a := by
    by_contra no
    refine cl (fun l hl x hx=>?_)
    by_contra bad
    exact no ⟨l,hl,x,hx,by omega,by omega⟩
  obtain ⟨j,hj⟩ := rows_mem (n:=i) hl
  apply optMap_none hj
  rw [ap_pair (by omega),optMap_none (names_row (i+j) hx) (apEntry_pair_none an lo hi)]
  rfl

theorem copied_quad {W : Word} {b a : ℕ} (ba : b<a) (an : a<W.length+1) (big : 2≤ W.length) :
    copied (encode W++[([b,a,W.length+1,W.length+1+1],1)])=
      (optMap (fun r : Row×ℕ=>(ap r.1 [b,a,W.length+1,W.length+1+1] 1).map (fun s=>(s,r.2)))
        (rows a (W.drop (a-1)))).map (encode W++·) := by
  have zl : (encode W).length≠1 := by rw [encode_len]; omega
  have e1 : fromEnd [b,a,W.length+1,W.length+1+1] (1+2)=a := rfl
  have e2 : fromEnd [b,a,W.length+1,W.length+1+1] (1+1)=W.length+1 := rfl
  rw [copied_concat zl]
  unfold copiedWith
  rw [e1,e2,if_neg (by
    rintro (h|h)
    · simp at h
    · omega),List.dropLast_concat,span_rows (by omega) an]

/-- No row of the pattern of a word is suitable, so no completion is triggered. -/
theorem encode_triv (z : Word) : ∀ r∈encode z,suitable r.1=true→Triv (encode z) r := by
  intro r hr su
  obtain ⟨j,fit,rfl⟩ := mem_rows hr
  revert su
  generalize z[j]=l
  intro su
  cases l <;> simp [rowOf,suitable] at su

/-! ## Raw calls are word calls -/

theorem tri_move {W : Word} {a : ℕ} (ok : Allowed (W++[.tri a])) (big : 2≤ W.length) (m : ℕ) :
    rawStep (encode (W++[.tri a])) m=(step (W++[.tri a]) m).map encode := by
  have an : a<W.length+1 := allowed_last ok
  have okW := allowed_prefix ok
  have form : encode (W++[.tri a])=encode W++[([a,W.length+1,W.length+1+1],1)] :=
    encode_snoc ..
  have zl : (encode W).length≠1 := by rw [encode_len]; omega
  have size : (encode W++[(([a,W.length+1,W.length+1+1] : Row),1)]).length≠2 := by
    rw [List.length_append,encode_len,List.length_singleton]; omega
  rw [form,step_tri]
  by_cases a0 : a=0
  · subst a0
    have hc := copied_tri_zero big
    have cs : case (encode W++[(([0,W.length+1,W.length+1+1] : Row),1)])=.del := by
      unfold case
      rw [if_neg size,if_pos hc]
    simp only [rawStep,cs]
    by_cases m0 : m=0
    · rw [if_pos m0,if_pos m0,if_pos trivial,List.dropLast_concat]; rfl
    · rw [if_neg m0,if_neg m0]; rfl
  · have len : (W.drop (a-1)).length=W.length+1-a := by rw [List.length_drop]; omega
    have bnd : ∀ l∈W.drop (a-1),∀ x∈names l,x≤ W.length+1 :=
      fun l hl x hx=>(allowed_names okW l (List.mem_of_mem_drop hl) x hx).trans (by omega)
    have hc : copied (encode W++[(([a,W.length+1,W.length+1+1] : Row),1)])=
        some (encode (W++(W.drop (a-1)).map (ren (sh a (W.drop (a-1)).length)))) := by
      rw [copied_tri (by omega) an big,
        copy_tri (by omega) (by omega) _ a le_rfl (by omega) bnd,Option.map_some,len,
        show a+(W.length+1-a)=W.length+1 by omega]
      unfold encode
      rw [rows_append,Nat.add_comm 1]
    have kd : kind (encode W++[(([a,W.length+1,W.length+1+1] : Row),1)])=.M := by
      rw [kind_concat zl]; simp
    have hM := M_of_triv hc (encode_triv _)
    have cs : case (encode W++[(([a,W.length+1,W.length+1+1] : Row),1)])=.M := by
      unfold case
      rw [if_neg size,hc,if_neg (by simp),kd]
    simp only [rawStep,cs]
    by_cases m0 : m=0
    · rw [if_pos m0,if_pos m0,if_neg a0,hM]; rfl
    · rw [if_neg m0,if_neg m0]; rfl

theorem quad_move {W : Word} {b a : ℕ} (ok : Allowed (W++[.quad b a])) (big : 2≤ W.length)
    (m : ℕ) : rawStep (encode (W++[.quad b a])) m=(step (W++[.quad b a]) m).map encode := by
  obtain ⟨ba,an⟩ : b<a ∧ a<W.length+1 := allowed_last ok
  have okW := allowed_prefix ok
  have len : (W.drop (a-1)).length=W.length+1-a := by rw [List.length_drop]; omega
  have bnd : ∀ l∈W.drop (a-1),∀ x∈names l,x≤ W.length+1 :=
    fun l hl x hx=>(allowed_names okW l (List.mem_of_mem_drop hl) x hx).trans (by omega)
  have form : encode (W++[.quad b a])=encode W++[([b,a,W.length+1,W.length+1+1],1)] :=
    encode_snoc ..
  have zl : (encode W).length≠1 := by rw [encode_len]; omega
  have size : (encode W++[(([b,a,W.length+1,W.length+1+1] : Row),1)]).length≠2 := by
    rw [List.length_append,encode_len,List.length_singleton]; omega
  have kd : kind (encode W++[(([b,a,W.length+1,W.length+1+1] : Row),1)])=.M := by
    rw [kind_concat zl]; simp
  have cop := copied_quad (W:=W) ba an big
  rw [form,step_quad]
  by_cases c : Clear b a (W.drop (a-1))
  · have hc : copied (encode W++[(([b,a,W.length+1,W.length+1+1] : Row),1)])=
        some (encode (W++(W.drop (a-1)).map (ren (att b a (W.drop (a-1)).length)))) := by
      rw [cop,copy_clear ba an _ a le_rfl (by omega) bnd c,Option.map_some,len,
        show a+(W.length+1-a)=W.length+1 by omega]
      unfold encode
      rw [rows_append,Nat.add_comm 1]
    have hM := M_of_triv hc (encode_triv _)
    have cs : case (encode W++[(([b,a,W.length+1,W.length+1+1] : Row),1)])=.M := by
      unfold case
      rw [if_neg size,hc,if_neg (by simp),kd]
    simp only [rawStep,cs]
    by_cases m0 : m=0
    · rw [if_pos m0,if_pos m0,if_pos c,hM]; rfl
    · rw [if_neg m0,if_neg m0]; rfl
  · have hc : copied (encode W++[(([b,a,W.length+1,W.length+1+1] : Row),1)])=none := by
      rw [cop,copy_blocked ba an _ a c]; rfl
    have cs : case (encode W++[(([b,a,W.length+1,W.length+1+1] : Row),1)])=.del := by
      unfold case
      rw [if_neg size,if_pos hc]
    simp only [rawStep,cs]
    by_cases m0 : m=0
    · rw [if_pos m0,if_pos m0,if_neg c,List.dropLast_concat]; rfl
    · rw [if_neg m0,if_neg m0]; rfl

/-- Above the base, each raw call on the pattern of an allowed word is the pattern of the
word call. -/
theorem word_move {w : Word} (ok : Allowed w) (big : 2<w.length) (m : ℕ) :
    rawStep (encode w) m=(step w m).map encode := by
  rcases nil_or_snoc w with rfl|⟨W,l,rfl⟩
  · simp at big
  · have bigW : 2≤ W.length := by
      simp only [List.length_append,List.length_singleton] at big; omega
    cases l with
    | tri a => exact tri_move ok bigW m
    | quad b a => exact quad_move ok bigW m

/-- The raw calculus stops at two rows; the word calculus does not. -/
theorem base_move {w : Word} (len : w.length=2) (m : ℕ) : rawStep (encode w) m=none := by
  have cs : case (encode w)=.zero := by
    unfold case
    rw [if_pos (by rw [encode_len]; exact len)]
  simp only [rawStep,cs]

theorem step_valid {w z : Word} {m : ℕ} (v : Valid (encode w)) (big : 2<w.length)
    (e : step w m=some z) : Valid (encode z) := by
  have raw := word_move (allowed_of_valid v) big m
  rw [e,Option.map_some] at raw
  exact raw_call_valid v raw

/-- Calls keep words allowed. -/
theorem step_allowed {w z : Word} {m : ℕ} (ok : Allowed w) (pre : [.tri 0,.quad 0 1]<+:w)
    (big : 2<w.length) (e : step w m=some z) : Allowed z :=
  allowed_of_valid (step_valid (encode_valid ok pre) big e)

theorem encode_acc {w : Word} (h : Acc RawShortWords.StepR w) :
    Valid (encode w)→Acc (RawCallOrder.StepR rawStep) (encode w) := by
  induction h with
  | intro w _ ih =>
    intro v
    refine Acc.intro _ ?_
    rintro Q ⟨m,hQ⟩
    have two : 2≤ w.length := by
      have := v.starts.length_le
      rwa [encode_len] at this
    rcases Nat.eq_or_lt_of_le two with eq|big
    · rw [base_move eq.symm] at hQ
      cases hQ
    · have raw := hQ
      rw [word_move (allowed_of_valid v) big m] at hQ
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hQ
      exact ih z ⟨m,hz⟩ (raw_call_valid v raw)

/-- The pattern of an allowed word over the base letters is ranked. -/
theorem short_words_ranked {w : Word} (ok : Allowed w) (pre : [.tri 0,.quad 0 1]<+:w) :
    Ranked (encode w) :=
  (ranked_iff_acc (encode_valid ok pre)).mpr
    (encode_acc (good_accessible w (allowed_good ok)) (encode_valid ok pre))

/-! ## Every short pattern is the pattern of a word -/

/-- The letter of a row with three or four entries. -/
def letterOf (r : Row×ℕ) : L :=
  match r.1 with
  | [a,_,_] => .tri a
  | [b,a,_,_] => .quad b a
  | _ => .tri 0

theorem rowOf_letterOf {i : ℕ} {r : Row×ℕ} (h : RowAt i r) (short : r.1.length≤ 4) :
    rowOf (letterOf r) i=r := by
  obtain ⟨s,l⟩ := r
  have sz : 3≤ s.length := h.nontrivial
  have own : fromEnd s 2=i := h.own
  have nxt : fromEnd s 1=i+1 := h.next
  have st : StepAllowed s.length l := h.step
  change s.length≤ 4 at short
  rcases s with _|⟨a,_|⟨x,_|⟨y,_|⟨z,_|⟨u,t⟩⟩⟩⟩⟩
  · simp at sz
  · simp at sz
  · simp at sz
  · change x=i at own
    change y=i+1 at nxt
    have l1 : l=1 := by
      simp only [StepAllowed,List.length_cons,List.length_nil] at st
      omega
    subst own nxt l1
    rfl
  · change y=i at own
    change z=i+1 at nxt
    have l1 : l=1 := by
      simp only [StepAllowed,List.length_cons,List.length_nil] at st
      omega
    subst own nxt l1
    rfl
  · simp only [List.length_cons] at short
    omega

theorem rows_letters : ∀ (P : Pat) (n : ℕ),(∀ j (h : j<P.length),RowAt (n+j) P[j])→
    (∀ r∈P,r.1.length≤ 4)→ rows n (P.map letterOf)=P
  | [],_,_,_ => rfl
  | r::P,n,ra,short => by
    have h0 : RowAt n r := ra 0 (by simp)
    have rest := rows_letters P (n+1) (fun j h=>by
      have := ra (j+1) (by simpa using h)
      simpa only [List.getElem_cons_succ,show n+(j+1)=n+1+j by omega] using this)
      (fun r hr=>short r (by simp [hr]))
    simp only [List.map_cons,rows,rest,rowOf_letterOf h0 (short r (by simp))]

/-- A valid pattern with rows of at most four entries is the pattern of an allowed word
that starts with the two base letters. -/
theorem short_valid_word {P : Pat} (v : Valid P) (short : ∀ r∈P,r.1.length≤ 4) :
    ∃ w : Word,[.tri 0,.quad 0 1]<+:w ∧ Allowed w ∧ encode w=P := by
  have e : encode (P.map letterOf)=P :=
    rows_letters P 1 (fun j h=>by simpa only [Nat.add_comm 1 j] using v.rows j h) short
  have v' : Valid (encode (P.map letterOf)) := by rw [e]; exact v
  exact ⟨P.map letterOf,prefix_of_valid v',allowed_of_valid v',e⟩

/-- Every valid literal basic Laver pattern all of whose rows have at most four entries
has a rank. -/
theorem short_patterns_ranked : ∀ P : Pat,Valid P→(∀ r∈P,r.1.length≤ 4)→Ranked P := by
  intro P v short
  obtain ⟨w,pre,ok,rfl⟩ := short_valid_word v short
  exact short_words_ranked ok pre

/-! Controls. -/

example : encode [.tri 0,.quad 0 1,.tri 2,.tri 2]=
    [([0,1,2],1),([0,1,2,3],1),([2,3,4],1),([2,4,5],1)] := by decide

example : encode [.tri 0,.quad 0 1]=base := by decide

example : Allowed [.tri 0,.quad 0 1,.tri 2,.tri 2] := by decide

/-- This pattern has a very long raw path, so its rank cannot be found by running it. -/
example : Ranked [([0,1,2],1),([0,1,2,3],1),([2,3,4],1),([2,4,5],1)] :=
  short_patterns_ranked _ (encode_valid (w:=[.tri 0,.quad 0 1,.tri 2,.tri 2])
    (by decide) (by decide)) (by decide)

example : ¬ Allowed [.tri 0,.quad 0 1,.tri 3] := by decide

example : ¬ Allowed [.tri 0,.quad 0 1,.quad 1 1] := by decide

/-- A terminal `tri 0` is deleted. -/
example : rawStep (encode [.tri 0,.quad 0 1,.tri 1,.tri 0]) 0=
    some (encode [.tri 0,.quad 0 1,.tri 1]) := by decide

/-- A terminal `tri a` repeats the suffix from `a` once. -/
example : rawStep (encode [.tri 0,.quad 0 1,.tri 2,.tri 2]) 0=
    some (encode [.tri 0,.quad 0 1,.tri 2,.quad 0 1,.tri 4]) := by decide

/-- A terminal `quad 0 a` redirects the name 0: the copied `tri 0` becomes `tri 3`. -/
example : rawStep (encode [.tri 0,.quad 0 1,.tri 0,.quad 0 3]) 0=
    some (encode [.tri 0,.quad 0 1,.tri 0,.tri 3]) := by decide

/-- A copied letter that names an address inside the band blocks the copy. -/
example : rawStep (encode [.tri 0,.quad 0 1,.tri 1,.quad 0 3]) 0=
    some (encode [.tri 0,.quad 0 1,.tri 1]) := by decide

/-- The raw calculus stops at the base. -/
example : rawStep (encode [.tri 0,.quad 0 1]) 0=none := by decide

end LogicUnity.CrossRepo.RawShortEncoding

#print axioms LogicUnity.CrossRepo.RawShortEncoding.word_move
#print axioms LogicUnity.CrossRepo.RawShortEncoding.short_valid_word
#print axioms LogicUnity.CrossRepo.RawShortEncoding.short_patterns_ranked
