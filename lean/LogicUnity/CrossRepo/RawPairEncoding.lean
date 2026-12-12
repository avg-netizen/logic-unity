import LogicUnity.CrossRepo.RawPairWords
import LogicUnity.CrossRepo.RawAffineTransient

/-! The three-letter word calculus of `RawPairWords` is the literal raw
calculus on patterns whose rows above the base are roots `(0,1,2,i,i+1)/2`,
limit nodes `(0,1,2,p,i,i+1)/3` and four-entry rows `(b,a,i,i+1)/1` with
`3 ≤ b`. Each raw call on the pattern of an allowed word is the pattern of
the word call, so these patterns are ranked. -/
namespace LogicUnity.CrossRepo.RawPairEncoding

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawReplicaSweep
open LogicUnity.CrossRepo.RawNodeProjection RawMacroLeaves RawTransientClosure
open LogicUnity.CrossRepo.RawCallOrder (rawStep)
open LogicUnity.CrossRepo.RawPairWords

/-- The row of a letter at index `i`. -/
def rowOf : L→ℕ→Row×ℕ
  | .root,i => ([0,1,2,i,i+1],2)
  | .ptr p,i => ([0,1,2,p,i,i+1],3)
  | .pair b a,i => ([b,a,i,i+1],1)

def rows : ℕ→Word→Pat
  | _,[] => []
  | n,l::s => rowOf l n::rows (n+1) s

def encode (w : Word) : Pat := base++rows 3 w

/-- A letter that may stand at address `n`. -/
def AllowedL (n : ℕ) : L→Prop
  | .root => True
  | .ptr p => 3≤ p ∧ p<n
  | .pair b a => 3≤ b ∧ b<a ∧ a<n

instance (n : ℕ) (l : L) : Decidable (AllowedL n l) := by
  cases l <;> unfold AllowedL <;> infer_instance

def Allowed (w : Word) : Prop := ∀ j (fit : j<w.length),AllowedL (j+3) w[j]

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

theorem mapRow_rowOf {a j d : ℕ} (a3 : 3≤ a) (aj : a≤ j) (l : L) :
    mapRow (sh a d) (rowOf l j)=rowOf (ren (sh a d) l) (j+d) := by
  have h0 : sh a d 0=0 := if_pos (by omega)
  have h1 : sh a d 1=1 := if_pos (by omega)
  have h2 : sh a d 2=2 := if_pos (by omega)
  have h3 : sh a d j=j+d := if_neg (by omega)
  have h4 : sh a d (j+1)=j+d+1 := by unfold sh; rw [if_neg (by omega)]; omega
  cases l <;> simp [mapRow,rowOf,ren,h0,h1,h2,h3,h4]

theorem rows_map {a j d : ℕ} (a3 : 3≤ a) (aj : a≤ j) (w : Word) :
    (rows j w).map (mapRow (sh a d))=rows (j+d) (w.map (ren (sh a d))) := by
  induction w generalizing j with
  | nil => rfl
  | cons l w ih =>
    simp only [rows,List.map_cons,mapRow_rowOf a3 aj,ih (by omega : a≤ j+1)]
    rw [show j+1+d=j+d+1 by omega]

theorem att_rowOf {b a d i : ℕ} (b3 : 3≤ b) (ba : b<a) (ai : a≤ i) (l : L) :
    mapRow (att b a d) (rowOf l i)=rowOf (ren (att b a d) l) (i+d) := by
  have h0 : att b a d 0=0 := if_pos (by omega)
  have h1 : att b a d 1=1 := if_pos (by omega)
  have h2 : att b a d 2=2 := if_pos (by omega)
  have h3 : att b a d i=i+d := by unfold att; rw [if_neg (by omega),if_neg (by omega)]
  have h4 : att b a d (i+1)=i+d+1 := by
    unfold att; rw [if_neg (by omega),if_neg (by omega)]; omega
  cases l <;> simp [mapRow,rowOf,ren,h0,h1,h2,h3,h4]

theorem rows_att {b a d i : ℕ} (b3 : 3≤ b) (ba : b<a) (ai : a≤ i) (w : Word) :
    (rows i w).map (mapRow (att b a d))=rows (i+d) (w.map (ren (att b a d))) := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    simp only [rows,List.map_cons,att_rowOf b3 ba ai,ih (by omega : a≤ i+1)]
    rw [show i+1+d=i+d+1 by omega]

theorem rows_blocks {a : ℕ} (a3 : 3≤ a) (B : Word) (k : ℕ) :
    rows a (blocks a B k)=RawTransientClosure.copies a (rows a B) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blocks,rows_append,ih,blocks_len,RawTransientClosure.copies,rows_len,rows_map a3 le_rfl]

/-! ## The pattern of a word -/

theorem encode_len (w : Word) : (encode w).length=w.length+2 := by
  simp only [encode,List.length_append,rows_len,show base.length=2 by decide]
  omega

theorem encode_snoc (w : Word) (l : L) :
    encode (w++[l])=encode w++[rowOf l (w.length+3)] := by
  simp only [encode,rows_append,rows,List.append_assoc,Nat.add_comm 3]

theorem encode_row {w : Word} {j : ℕ} (fit : j<w.length) :
    (encode w)[j+2]'(by rw [encode_len]; omega)=rowOf w[j] (j+3) := by
  simp only [encode,List.getElem_append_right (show base.length≤ j+2 by change 2≤ j+2; omega),
    show base.length=2 by decide,Nat.add_sub_cancel]
  simpa only [Nat.add_comm 3 j] using rows_entry (n:=3) fit

theorem rowOf_rowAt {n : ℕ} {l : L} (n3 : 3≤ n) (ok : AllowedL n l) : RowAt n (rowOf l n) := by
  cases l with
  | root => exact root_row n3
  | ptr p =>
    obtain ⟨p3,pn⟩ : 3≤ p ∧ p<n := ok
    refine ⟨?_,by simp [rowOf],by simp [rowOf,fromEnd],by simp [rowOf,fromEnd],?_⟩
    · simp [rowOf,Increasing,List.pairwise_cons]
      omega
    · simp [rowOf,StepAllowed]
  | pair b a =>
    obtain ⟨b3,ba,an⟩ : 3≤ b ∧ b<a ∧ a<n := ok
    refine ⟨?_,by simp [rowOf],by simp [rowOf,fromEnd],by simp [rowOf,fromEnd],?_⟩
    · simp [rowOf,Increasing,List.pairwise_cons]
      omega
    · simp [rowOf,StepAllowed]

theorem encode_valid {w : Word} (ok : Allowed w) : Valid (encode w) := by
  refine ⟨List.prefix_append ..,?_⟩
  intro i fit
  by_cases early : i<2
  · have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl
    · change RowAt 1 ([0,1,2],1)
      exact ⟨by simp [Increasing,List.pairwise_cons],by decide,by decide,by decide,
        by simp [StepAllowed]⟩
    · change RowAt 2 ([0,1,2,3],1)
      exact ⟨by simp [Increasing,List.pairwise_cons],by decide,by decide,by decide,
        by simp [StepAllowed]⟩
  · let j := i-2
    have atI : j+2=i := by dsimp [j]; omega
    have fitJ : j<w.length := by rw [encode_len] at fit; omega
    have eq : (encode w)[i]=rowOf w[j] (i+1) := by
      have row := encode_row fitJ
      have address : j+3=i+1 := by omega
      simpa only [atI,address] using row
    rw [eq]
    exact rowOf_rowAt (by omega) (by simpa only [show j+3=i+1 by omega] using ok j fitJ)

theorem allowed_good {w : Word} (ok : Allowed w) : Good w := by
  intro l hl
  obtain ⟨j,fit,eq⟩ := List.getElem_of_mem hl
  have h := ok j fit
  rw [eq] at h
  cases l with
  | root => trivial
  | ptr p => exact h.1
  | pair b a => exact ⟨h.1,h.2.1⟩

theorem allowed_of_good_valid {w : Word} (g : Good w) (v : Valid (encode w)) : Allowed w := by
  intro j fit
  have r := v.rows (j+2) (by rw [encode_len]; omega)
  rw [encode_row fit] at r
  have gl := g _ (List.getElem_mem fit)
  have inc := r.increasing
  revert gl inc
  generalize w[j]=l
  intro gl inc
  cases l with
  | root => trivial
  | ptr p =>
    simp [rowOf,Increasing,List.pairwise_cons] at inc
    exact ⟨gl,by omega⟩
  | pair b a =>
    simp [rowOf,Increasing,List.pairwise_cons] at inc
    exact ⟨gl.1,gl.2,by omega⟩

/-- Allowed words are the good words whose pattern is a valid pattern. -/
theorem allowed_iff {w : Word} : Allowed w ↔ Good w ∧ Valid (encode w) :=
  ⟨fun ok=>⟨allowed_good ok,encode_valid ok⟩,fun h=>allowed_of_good_valid h.1 h.2⟩

theorem allowed_prefix {W : Word} {l : L} (ok : Allowed (W++[l])) : Allowed W := by
  intro j fit
  have := ok j (by simp only [List.length_append,List.length_singleton]; omega)
  rwa [List.getElem_append_left fit] at this

theorem allowed_last {W : Word} {l : L} (ok : Allowed (W++[l])) : AllowedL (W.length+3) l := by
  have := ok W.length (by simp)
  simpa using this

theorem allowed_names {w : Word} (ok : Allowed w) : ∀ l∈w,∀ x∈names l,x≤ w.length+3 := by
  intro l hl x hx
  obtain ⟨j,fit,eq⟩ := List.getElem_of_mem hl
  have h := ok j fit
  rw [eq] at h
  cases l with
  | root => simp [names] at hx
  | ptr p =>
    obtain ⟨_,pn⟩ : 3≤ p ∧ p<j+3 := h
    simp only [names,List.mem_singleton] at hx
    omega
  | pair b a =>
    obtain ⟨_,ba,an⟩ : 3≤ b ∧ b<a ∧ a<j+3 := h
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

/-! ## The copy made by a four-entry row -/

theorem optMap_none {α β : Type} {f : α→Option β} :
    ∀ {l : List α} {x : α},x∈l → f x=none → optMap f l=none
  | y::ys,x,hx,hf => by
    rcases List.mem_cons.mp hx with rfl|h
    · simp [optMap,hf]
    · have rest := optMap_none h hf
      cases hy : f y <;> simp [optMap,hy,rest]

theorem apEntry_pair_keep {b a n x : ℕ} (ba : b<a) (an : a<n) (xn : x≤ n)
    (cl : x≤ b ∨ a≤ x) : apEntry [b,a,n,n+1] 1 x=some (att b a (n-a) x) := by
  have e1 : fromEnd [b,a,n,n+1] (1+1)=n := rfl
  have e2 : fromEnd [b,a,n,n+1] (1+2)=a := rfl
  have e4 : ([b,a,n,n+1] : Row).headD 0=b := rfl
  unfold apEntry att
  rw [e1,e2,e4,if_neg (by omega)]
  by_cases h1 : x<b
  · rw [if_pos h1,if_pos h1]
  · rw [if_neg h1,if_neg h1]
    have xb : x=b ∨ a≤ x := by omega
    rcases xb with rfl|ax
    · rw [if_pos ba,if_pos ba]
      simp
    · rw [if_neg (by omega),if_neg (by omega)]
      congr 1
      omega

theorem apEntry_pair_none {b a n x : ℕ} (an : a<n) (lo : b<x) (hi : x<a) :
    apEntry [b,a,n,n+1] 1 x=none := by
  have e1 : fromEnd [b,a,n,n+1] (1+1)=n := rfl
  have e2 : fromEnd [b,a,n,n+1] (1+2)=a := rfl
  have e4 : ([b,a,n,n+1] : Row).headD 0=b := rfl
  unfold apEntry
  rw [e1,e2,e4,if_neg (by omega),if_neg (by omega),if_pos hi,if_neg]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem ap_pair {b a n : ℕ} (a0 : a≠0) (s : Row) :
    ap s [b,a,n,n+1] 1=optMap (apEntry [b,a,n,n+1] 1) s := by
  unfold ap
  rw [if_neg]
  rintro (h|h)
  · simp at h
  · exact a0 h

theorem rowOf_bound {n i : ℕ} {l : L} (n2 : 2≤ n) (lt : i<n) (bound : ∀ x∈names l,x≤ n) :
    ∀ x∈(rowOf l i).1,x≤ n := by
  intro x hx
  cases l with
  | root =>
    simp only [rowOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  | ptr p =>
    have := bound p (by simp [names])
    simp only [rowOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  | pair b a =>
    have := bound b (by simp [names])
    have := bound a (by simp [names])
    simp only [rowOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

theorem rowOf_clear {b a i : ℕ} {l : L} (b3 : 3≤ b) (ai : a≤ i)
    (cl : ∀ x∈names l,x≤ b ∨ a≤ x) : ∀ x∈(rowOf l i).1,x≤ b ∨ a≤ x := by
  intro x hx
  cases l with
  | root =>
    simp only [rowOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  | ptr p =>
    have := cl p (by simp [names])
    simp only [rowOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  | pair b' a' =>
    have := cl b' (by simp [names])
    have := cl a' (by simp [names])
    simp only [rowOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

theorem names_row {l : L} {x : ℕ} (i : ℕ) (hx : x∈names l) : x∈(rowOf l i).1 := by
  cases l with
  | root => simp [names] at hx
  | ptr p =>
    simp only [names,List.mem_singleton] at hx
    simp [rowOf,hx]
  | pair b a =>
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [rowOf]

/-- A clear interval is copied letter by letter. -/
theorem copy_clear {b a n : ℕ} (b3 : 3≤ b) (ba : b<a) (an : a<n) (S : Word) (i : ℕ)
    (ai : a≤ i) (fit : i+S.length≤ n) (bound : ∀ l∈S,∀ x∈names l,x≤ n) (cl : Clear b a S) :
    optMap (fun r : Row×ℕ=>(ap r.1 [b,a,n,n+1] 1).map (fun s=>(s,r.2))) (rows i S)=
      some (rows (i+(n-a)) (S.map (ren (att b a (n-a))))) := by
  rw [←rows_att b3 ba ai]
  apply optMap_eq_map
  intro r hr
  obtain ⟨j,fitJ,rfl⟩ := mem_rows hr
  have mem : S[j]∈S := List.getElem_mem fitJ
  have bd := rowOf_bound (i:=i+j) (by omega) (by omega) (bound _ mem)
  have clr := rowOf_clear (i:=i+j) b3 (by omega) (cl _ mem)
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

theorem copied_pair {W : Word} {b a : ℕ} (b3 : 3≤ b) (ba : b<a) (an : a<W.length+3) :
    copied (encode W++[([b,a,W.length+3,W.length+3+1],1)])=
      (optMap (fun r : Row×ℕ=>(ap r.1 [b,a,W.length+3,W.length+3+1] 1).map (fun s=>(s,r.2)))
        (rows a (W.drop (a-3)))).map (encode W++·) := by
  have zl : (encode W).length≠1 := by rw [encode_len]; omega
  have e1 : fromEnd [b,a,W.length+3,W.length+3+1] (1+2)=a := rfl
  have e2 : fromEnd [b,a,W.length+3,W.length+3+1] (1+1)=W.length+3 := rfl
  have sp : ((encode W++[(([b,a,W.length+3,W.length+3+1] : Row),1)]).drop (a-1)).take
      (W.length+3-a)=rows a (W.drop (a-3)) := by
    rw [List.drop_append_of_le_length (by rw [encode_len]; omega),
      List.take_append_of_le_length (by rw [List.length_drop,encode_len]; omega),
      List.take_of_length_le (by rw [List.length_drop,encode_len]; omega)]
    unfold encode
    rw [List.drop_append,List.drop_of_length_le (by change 2≤ a-1; omega),List.nil_append,
      rows_drop,show base.length=2 from rfl,show a-1-2=a-3 by omega,show 3+(a-3)=a by omega]
  rw [copied_concat zl]
  unfold copiedWith
  rw [e1,e2,if_neg (by
    rintro (h|h)
    · simp at h
    · omega),List.dropLast_concat,sp]

/-- No row of the pattern of a word triggers completion. -/
theorem encode_triv (z : Word) : ∀ r∈encode z,suitable r.1=true→Triv (encode z) r := by
  intro r hr su
  rcases List.mem_append.mp hr with hb|hrow
  · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl <;> simp [suitable] at su
  · obtain ⟨j,fit,rfl⟩ := mem_rows hrow
    revert su
    generalize z[j]=l
    intro su
    cases l with
    | root => exact triv_root _ (getD_one_base _) _
    | ptr p => simp [rowOf,suitable] at su
    | pair b a => simp [rowOf,suitable] at su

/-! ## Raw calls are word calls -/

theorem root_move (W : Word) (m : ℕ) :
    rawStep (encode (W++[.root])) m=(step (W++[.root]) m).map encode := by
  have c : case (encode W++[rowOf .root (W.length+3)])=.successor := by
    rw [encode]
    exact (case_node _ 0 _).trans (if_pos rfl)
  rw [encode_snoc,step_root]
  simp only [rawStep,c,List.dropLast_concat]
  by_cases z : m=0 <;> simp [z]

theorem ptr_move {W : Word} {p : ℕ} (ok : Allowed (W++[.ptr p])) (m : ℕ) :
    rawStep (encode (W++[.ptr p])) m=(step (W++[.ptr p]) m).map encode := by
  obtain ⟨p3,pn⟩ : 3≤ p ∧ p<W.length+3 := allowed_last ok
  have okW := allowed_prefix ok
  have split : W.take (p-3)++W.drop (p-3)=W := List.take_append_drop ..
  have fitU : (W.take (p-3)).length+3=p := by rw [List.length_take]; omega
  have entire : encode W=encode (W.take (p-3))++rows p (W.drop (p-3)) := by
    conv_lhs => rw [←split]
    simp only [encode,rows_append,List.append_assoc,
      show 3+(W.take (p-3)).length=p by omega]
  have addr : (encode (W.take (p-3))).length+1=p := by rw [encode_len]; omega
  have nonempty : 0<(rows p (W.drop (p-3))).length := by
    rw [rows_len,List.length_drop]; omega
  have bd := valid_suffix_bounds (encode_valid okW) entire addr
  have node : rowOf (.ptr p) (W.length+3)=nodeRow p (W.length+3) := by
    simp [rowOf,nodeRow,show p≠0 by omega]
  have c : case (encode (W++[.ptr p]))=.limit := by
    rw [encode_snoc,node,encode,case_node,if_neg (by omega)]
  have form : encode (W++[.ptr p])=
      (encode (W.take (p-3))++rows p (W.drop (p-3)))++[nodeRow p (W.length+3)] := by
    rw [encode_snoc,node,entire]
  simp only [rawStep,c]
  rw [form,E_suffix addr p3 nonempty bd,layout_copies,step_ptr,Option.map_some,
    ←rows_blocks p3]
  congr 1
  simp only [encode,rows_append,List.append_assoc,show 3+(W.take (p-3)).length=p by omega]

theorem pair_move {W : Word} {b a : ℕ} (ok : Allowed (W++[.pair b a])) (m : ℕ) :
    rawStep (encode (W++[.pair b a])) m=(step (W++[.pair b a]) m).map encode := by
  obtain ⟨b3,ba,an⟩ : 3≤ b ∧ b<a ∧ a<W.length+3 := allowed_last ok
  have okW := allowed_prefix ok
  have len : (W.drop (a-3)).length=W.length+3-a := by rw [List.length_drop]; omega
  have bnd : ∀ l∈W.drop (a-3),∀ x∈names l,x≤ W.length+3 :=
    fun l hl=>allowed_names okW l (List.mem_of_mem_drop hl)
  have form : encode (W++[.pair b a])=encode W++[([b,a,W.length+3,W.length+3+1],1)] :=
    encode_snoc ..
  have zl : (encode W).length≠1 := by rw [encode_len]; omega
  have size : (encode W++[(([b,a,W.length+3,W.length+3+1] : Row),1)]).length≠2 := by
    rw [List.length_append,encode_len]; simp
  have kd : kind (encode W++[(([b,a,W.length+3,W.length+3+1] : Row),1)])=.M := by
    rw [kind_concat zl]; simp
  have cop := copied_pair (W:=W) b3 ba an
  rw [form,step_pair]
  by_cases c : Clear b a (W.drop (a-3))
  · have hc : copied (encode W++[(([b,a,W.length+3,W.length+3+1] : Row),1)])=
        some (encode (W++(W.drop (a-3)).map (ren (att b a (W.drop (a-3)).length)))) := by
      rw [cop,copy_clear b3 ba an _ a le_rfl (by omega) bnd c,Option.map_some,len,
        show a+(W.length+3-a)=W.length+3 by omega]
      unfold encode
      rw [rows_append,List.append_assoc,Nat.add_comm 3]
    have hM := M_of_triv hc (encode_triv _)
    have cs : case (encode W++[(([b,a,W.length+3,W.length+3+1] : Row),1)])=.M := by
      unfold case
      rw [if_neg size,hc,if_neg (by simp),kd]
    simp only [rawStep,cs]
    by_cases m0 : m=0
    · rw [if_pos m0,if_pos m0,if_pos c,hM]; rfl
    · rw [if_neg m0,if_neg m0]; rfl
  · have hc : copied (encode W++[(([b,a,W.length+3,W.length+3+1] : Row),1)])=none := by
      rw [cop,copy_blocked ba an _ a c]; rfl
    have cs : case (encode W++[(([b,a,W.length+3,W.length+3+1] : Row),1)])=.del := by
      unfold case
      rw [if_neg size,if_pos hc]
    simp only [rawStep,cs]
    by_cases m0 : m=0
    · rw [if_pos m0,if_pos m0,if_neg c,List.dropLast_concat]; rfl
    · rw [if_neg m0,if_neg m0]; rfl

/-- Each raw call on the pattern of an allowed word is the pattern of the word call. -/
theorem word_move {w : Word} (ok : Allowed w) (m : ℕ) :
    rawStep (encode w) m=(step w m).map encode := by
  rcases nil_or_snoc w with rfl|⟨W,l,rfl⟩
  · simp [rawStep,encode,rows,step_nil,case,base]
  · cases l with
    | root => exact root_move W m
    | ptr p => exact ptr_move ok m
    | pair b a => exact pair_move ok m

theorem step_allowed {w z : Word} {m : ℕ} (ok : Allowed w) (e : step w m=some z) :
    Allowed z := by
  have raw := word_move ok m
  rw [e,Option.map_some] at raw
  exact allowed_of_good_valid (good_step (allowed_good ok) e)
    (raw_call_valid (encode_valid ok) raw)

theorem encode_acc {w : Word} (h : Acc RawPairWords.StepR w) :
    Allowed w→Acc (RawCallOrder.StepR rawStep) (encode w) := by
  induction h with
  | intro w _ ih =>
    intro ok
    refine Acc.intro _ ?_
    rintro Q ⟨m,hQ⟩
    rw [word_move ok m] at hQ
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hQ
    exact ih z ⟨m,hz⟩ (step_allowed ok hz)

/-- Every pattern made of roots, limit nodes and four-entry rows with head at least
three is ranked. -/
theorem pair_patterns_ranked : ∀ w,Allowed w→Ranked (encode w) :=
  fun w ok=>(ranked_iff_acc (encode_valid ok)).mpr
    (encode_acc (good_accessible w (allowed_good ok)) ok)

/-! Controls. The first pattern is Qi's `P_EP`. -/

example : encode [.root,.ptr 3,.pair 3 4,.ptr 5]=
    base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([0,1,2,5,6,7],3)] := by decide

example : Allowed [.root,.ptr 3,.pair 3 4,.ptr 5] := by decide

example : Ranked (encode [.root,.ptr 3,.pair 3 4,.ptr 5]) :=
  pair_patterns_ranked _ (by decide)

example : ¬ Allowed [.root,.pair 0 3] := by decide

example : ¬ Allowed [.root,.ptr 4] := by decide

/-- The four-entry row of `P_EP` moves a reference: the raw call is the transient step
and its target is the pattern of the word call. -/
example : rawStep (encode [.root,.ptr 3,.pair 3 4]) 0=
    some (encode [.root,.ptr 3,.ptr 4]) := by decide

/-- A copied letter that names an address inside the band blocks the copy. -/
example : rawStep (encode [.root,.root,.ptr 4,.pair 3 5]) 0=
    some (encode [.root,.root,.ptr 4]) := by decide

end LogicUnity.CrossRepo.RawPairEncoding

#print axioms LogicUnity.CrossRepo.RawPairEncoding.word_move
#print axioms LogicUnity.CrossRepo.RawPairEncoding.pair_patterns_ranked
