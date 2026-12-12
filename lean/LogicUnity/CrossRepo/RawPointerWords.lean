import LogicUnity.CrossRepo.RawNodeProjection

/-! The M-free problem is an address-only word rewriting
problem. Each non-base row records a root marker or one
strictly backward pointer. Openings repeat a suffix and
rebase all pointers internal to each new copy. -/
namespace LogicUnity.CrossRepo.RawPointerWords

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawReplicaSweep
open LogicUnity.CrossRepo.RawNodeProjection RawCallOrder RawMacroLeaves

abbrev Word := List ℕ

def nodes : ℕ→Word→Pat
  | _,[] => []
  | n,p::s => nodeRow p n::nodes (n+1) s

def encode (w : Word) : Pat := base++nodes 3 w

def Allowed (w : Word) : Prop :=
  ∀ j (fit : j< w.length),w[j]=0 ∨ 3≤ w[j] ∧ w[j]< j+3

def blocks (a : ℕ) (B : Word) : ℕ→Word
  | 0 => []
  | k+1 => blocks a B k++B.map (sh a (B.length*k))

def step (w : Word) (m : ℕ) : Option Word :=
  match w.getLast? with
  | none => none
  | some 0 => if m=0 then some w.dropLast else none
  | some (a+1) =>
    let U := w.dropLast.take (a+1-3)
    let B := w.dropLast.drop (a+1-3)
    some (U++blocks (a+1) B (2^(m+1)))

theorem nodes_len (n : ℕ) (w : Word) : (nodes n w).length=w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons x w ih => simp [nodes,ih]

theorem nodes_append (n : ℕ) (u v : Word) :
    nodes n (u++v)=nodes n u++nodes (n+u.length) v := by
  induction u generalizing n with
  | nil => simp [nodes]
  | cons x u ih =>
    simp only [List.cons_append,nodes,List.length_cons,ih,List.cons.injEq,true_and]
    rw [show n+1+u.length=n+(u.length+1) by omega]

theorem nodes_entry {n : ℕ} {w : Word} {j : ℕ} (fit : j< w.length) :
    (nodes n w)[j]'(by simpa only [nodes_len] using fit)=nodeRow w[j] (n+j) := by
  induction w generalizing n j with
  | nil => simp at fit
  | cons x w ih =>
    cases j with
    | zero => simp [nodes]
    | succ j =>
      rw [show n+(j+1)=n+1+j by omega]
      exact ih (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using fit)

theorem nodes_map {a j d : ℕ} (a3 : 3≤ a) (aj : a≤ j) (w : Word)
    (valid : ∀ p∈w,p=0 ∨ 3≤ p) :
    (nodes j w).map (mapRow (sh a d))=nodes (j+d) (w.map (sh a d)) := by
  induction w generalizing j with
  | nil => rfl
  | cons p w ih =>
    simp only [nodes,List.map_cons,mapped_node a3 aj (valid p (List.mem_cons_self ..)),
      ih (by omega : a≤ j+1) (fun q h=>valid q (List.mem_cons_of_mem p h))]
    rw [show sh a d j=j+d from if_neg (by omega),show j+1+d=j+d+1 by omega]

theorem enc_len (w : Word) : (encode w).length=w.length+2 := by
  simp only [encode,List.length_append,nodes_len,show base.length=2 by decide]
  omega

theorem encode_row {w : Word} {j : ℕ} (fit : j< w.length) :
    (encode w)[j+2]'(by rw [enc_len]; omega)=nodeRow w[j] (j+3) := by
  simp only [encode,List.getElem_append_right (show base.length≤ j+2 by change 2≤ j+2; omega),
    show base.length=2 by decide,Nat.add_sub_cancel]
  simpa only [Nat.add_comm 3 j] using nodes_entry (n:=3) fit

theorem encode_valid_iff {w : Word} : Valid (encode w) ↔ Allowed w := by
  constructor
  · intro v j fit
    have a := v.rows (j+2) (by rw [enc_len]; omega)
    rw [encode_row fit] at a
    by_cases zero : w[j]=0
    · exact .inl zero
    · right
      have b := a.increasing
      simp [nodeRow,zero,Increasing,List.pairwise_cons] at b
      omega
  · intro ok
    refine ⟨List.prefix_append ..,?_⟩
    intro i fit
    by_cases early : i<2
    · have e : i=0 ∨ i=1 := by omega
      rcases e with rfl|rfl
      · change RowAt 1 ([0,1,2],1)
        exact ⟨by simp [Increasing,List.pairwise_cons],by decide,by decide,by decide,by simp [StepAllowed]⟩
      · change RowAt 2 ([0,1,2,3],1)
        exact ⟨by simp [Increasing,List.pairwise_cons],by decide,by decide,by decide,by simp [StepAllowed]⟩
    · let j := i-2
      have atI : j+2=i := by dsimp [j]; omega
      have fitJ : j< w.length := by rw [enc_len] at fit; omega
      have eq : (encode w)[i]=(nodeRow w[j] (i+1)) := by
        have row := encode_row fitJ
        have address : j+3=i+1 := by omega
        simpa only [atI,address] using row
      rw [eq]
      exact node_row (by omega) (by simpa only [show j+3=i+1 by omega] using ok j fitJ)

theorem encode_pure {w : Word} (ok : Allowed w) : Pure (encode w) := by
  apply (pure_rows (encode_valid_iff.mpr ok)).mpr
  intro i fit past
  let j := i-2
  have hi : j+2=i := by dsimp [j]; omega
  have fitJ : j< w.length := by rw [enc_len] at fit; omega
  have addr : j+3=i+1 := by omega
  exact ⟨w[j],addr ▸ ok j fitJ,by simpa only [hi,addr] using encode_row fitJ⟩

def pointer (r : Row×ℕ) : ℕ :=
  let p := fromEnd r.1 3
  if 3≤ p then p else 0

theorem pointer_node {a n : ℕ} (ok : a=0 ∨ 3≤ a) :
    pointer (nodeRow a n)=a := by
  rcases ok with rfl|lo
  · simp [pointer,nodeRow,fromEnd]
  · simp [pointer,nodeRow,fromEnd,show a≠0 by omega,lo]

def decode (P : Pat) : Word := (P.drop 2).map pointer

theorem decode_encode {w : Word} (ok : Allowed w) : decode (encode w)=w := by
  have shape : decode (encode w)=(nodes 3 w).map pointer := by simp [decode,encode,base]
  rw [shape]
  apply List.ext_getElem (by simp [nodes_len])
  intro j left right
  rw [List.getElem_map,nodes_entry right]
  exact pointer_node ((ok j right).elim .inl (fun h=>.inr h.1))

theorem encode_decode {P : Pat} (v : Valid P) (pure : Pure P) :
    encode (decode P)=P := by
  have len : (encode (decode P)).length=P.length := by
    have two := v.base_len
    simp only [enc_len,decode,List.length_map,List.length_drop]
    omega
  apply List.ext_getElem len
  intro j inside fit
  by_cases early : j<2
  · have eb : j< base.length := by change j<2; exact early
    exact ((List.prefix_append base (nodes 3 (decode P))).getElem eb).symm.trans (v.starts.getElem eb)
  · let i := j-2
    have index : i+2=j := by dsimp [i]; omega
    have ok : i<(decode P).length := by simp [decode]; omega
    obtain ⟨a,ord,row⟩ := (pure_rows v).mp pure j fit (by omega)
    have val : (decode P)[i]=a := by
      simp only [decode,List.getElem_map,List.getElem_drop,show 2+i=j by omega,row]
      exact pointer_node (ord.elim .inl (fun h=>.inr h.1))
    have new := encode_row ok
    rw [val] at new
    exact (by simpa only [index,show i+3=j+1 by omega] using new : (encode (decode P))[j]=_).trans row.symm

theorem nodes_blocks {a : ℕ} (a3 : 3≤ a) (B : Word) (valid : ∀ p∈B,p=0 ∨ 3≤ p)
    (pos : 0<(nodes a B).length)
    (bd : ∀ r∈nodes a B,∀ x∈r.1,x≤ a+(nodes a B).length) (k : ℕ) :
    nodes a (blocks a B k)=(suffixLayout a (nodes a B) pos bd).blocks a k := by
  have len (k : ℕ) : (blocks a B k).length=B.length*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [blocks,List.length_append,List.length_map,ih,Nat.mul_succ]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blocks,nodes_append,ih,len,Layout.blocks]
    simp only [suffixLayout,nodes_len,Nat.add_sub_cancel_left]
    rw [nodes_map a3 le_rfl B valid]

theorem encode_snoc (w : Word) (p : ℕ) :
    encode (w++[p])=encode w++[nodeRow p (3+w.length)] := by
  simp only [encode,nodes_append,nodes,List.append_assoc]

theorem word_move {w : Word} (ok : Allowed w) (m : ℕ) :
    rawStep (encode w) m=(step w m).map encode := by
  cases last : w.getLast? with
  | none =>
    have nil : w=[] := List.getLast?_eq_none_iff.mp last
    subst w
    simp [rawStep,encode,nodes,step,case,base]
  | some p =>
    let W := w.dropLast
    have whole : w=W++[p] := (List.dropLast_append_getLast? p (by rw [last]; simp)).symm
    have form : encode w=encode W++[nodeRow p (3+W.length)] :=
      (congrArg encode whole).trans (encode_snoc ..)
    have ij : W.length< w.length := by rw [whole]; simp
    have row : w[W.length]=p := by
      have z : w[W.length]?=(W++[p])[W.length]? := by rw [whole]
      rw [List.getElem?_eq_getElem ij,List.getElem?_append_right le_rfl,Nat.sub_self] at z
      exact Option.some.inj z
    have permit := ok W.length ij
    rw [row] at permit
    rcases permit with rfl|⟨p3,pr⟩
    · have c : case (encode w)=.successor := by rw [form,encode,case_node,if_pos rfl]
      rw [rawStep,c,form,step,last]
      simp only [List.dropLast_concat]
      by_cases z : m=0 <;> simp [z,W]
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
      let a := b+1
      let U := W.take (a-3)
      let B := W.drop (a-3)
      have split : U++B=W := List.take_append_drop ..
      have fitU : U.length+3=a := by
        simp only [U,List.length_take,Nat.min_eq_left (by dsimp [a]; omega : a-3≤ W.length)]
        dsimp [a]; omega
      let P := encode U
      let D := nodes a B
      have entire : encode W=P++D := by
        rw [←split]
        simp only [encode,nodes_append,List.append_assoc,show 3+U.length=a by omega,P,D]
      have addr : P.length+1=a := by simp only [P,enc_len]; omega
      have lens : W.length=U.length+B.length := by rw [←List.length_append,split]
      have nonempty : 0< D.length := by simp only [D,nodes_len]; dsimp [a] at fitU; omega
      have wv := encode_valid_iff.mpr ok
      have oldV : Valid (encode W) := by
        have h : 2<(encode w).length := by rw [enc_len]; omega
        have v' := wv.dropLast h
        rw [form,List.dropLast_concat] at v'
        exact v'
      have bd := valid_suffix_bounds oldV entire addr
      have a3 : 3≤ a := p3
      have pForm : encode w=(P++D)++[nodeRow a (3+W.length)] := by rw [form,entire]
      have c : case (encode w)=.limit := by
        rw [form,encode,case_node,if_neg (by omega)]
      have bw : ∀ x∈B,x=0 ∨ 3≤ x := by
        intro x hx
        have wmem : x∈w := by
          rw [whole,←split]
          exact List.mem_append_left _ (List.mem_append_right _ hx)
        obtain ⟨j,fit,eq⟩ := List.getElem_of_mem wmem
        rcases eq ▸ ok j fit with q|q
        · exact .inl q
        · exact .inr q.1
      rw [rawStep,c,pForm,E_suffix addr a3 nonempty bd,step,last,Option.map_some]
      change some (P++(suffixLayout a D nonempty bd).blocks a (2^(m+1)))=
        some (encode (U++blocks a B (2^(m+1))))
      apply congrArg some
      simp only [encode,nodes_append,show 3+U.length=a by omega,←List.append_assoc]
      change P++(suffixLayout a D nonempty bd).blocks a (2^(m+1))=
        P++nodes a (blocks a B (2^(m+1)))
      rw [nodes_blocks a3 B bw nonempty bd]

theorem word_move_valid {w z : Word} (ok : Allowed w) {m : ℕ} (e : step w m=some z) : Allowed z := by
  have raw := word_move ok m
  rw [e,Option.map_some] at raw
  exact encode_valid_iff.mp (raw_call_valid (encode_valid_iff.mpr ok) raw)

theorem rank_iff_word {w : Word} (ok : Allowed w) :
    Ranked (encode w) ↔ Acc (StepR step) w := by
  rw [ranked_iff_acc (encode_valid_iff.mpr ok)]
  constructor
  · intro well
    by_contra bad
    obtain ⟨path,initial,go⟩ := not_acc_iff_exists_descending_chain.mp bad
    have every (n : ℕ) : Allowed (path n) := by
      induction n with
      | zero => exact initial.symm ▸ ok
      | succ n ih =>
        obtain ⟨m,e⟩ := go n
        exact word_move_valid ih e
    have projected (n : ℕ) : StepR rawStep (encode (path (n+1))) (encode (path n)) := by
      obtain ⟨m,e⟩ := go n
      exact ⟨m,(word_move (every n) m).trans (by rw [e]; rfl)⟩
    exact (not_acc_iff_exists_descending_chain.mpr ⟨encode ∘ path,congrArg encode initial,projected⟩) well
  · intro word
    by_contra bad
    obtain ⟨path,initial,go⟩ := not_acc_iff_exists_descending_chain.mp bad
    have every (n : ℕ) : Valid (path n) ∧ Pure (path n) := by
      induction n with
      | zero => exact initial.symm ▸ ⟨encode_valid_iff.mpr ok,encode_pure ok⟩
      | succ n ih =>
        obtain ⟨m,e⟩ := go n
        exact ⟨raw_call_valid ih.1 e,pure_closed ih.1 ih.2 (go n)⟩
    have dec (n : ℕ) : encode (decode (path n))=path n := encode_decode (every n).1 (every n).2
    have allowed (n : ℕ) : Allowed (decode (path n)) :=
      encode_valid_iff.mp ((dec n).symm ▸ (every n).1)
    have projected (n : ℕ) : StepR step (decode (path (n+1))) (decode (path n)) := by
      obtain ⟨m,e⟩ := go n
      have raw := word_move (allowed n) m
      rw [dec,e,←dec (n+1)] at raw
      refine ⟨m,?_⟩
      cases rw : step (decode (path n)) m with
      | none => simp [rw] at raw
      | some z =>
        have equal : encode z=encode (decode (path (n+1))) :=
          (Option.some.inj (raw.trans (by rw [rw]; rfl))).symm
        have zgood := word_move_valid (allowed n) rw
        have q := congrArg decode equal
        rw [decode_encode zgood,decode_encode (allowed (n+1))] at q
        exact congrArg some q
    have starts : decode (path 0)=w := (congrArg decode initial).trans (decode_encode ok)
    exact (not_acc_iff_exists_descending_chain.mpr ⟨decode ∘ path,starts,projected⟩) word

theorem I1_word_and_M :
    (∀ P,Valid P→Ranked P) ↔ (∀ w,Allowed w→Acc (StepR step) w) ∧ NoRecurringM := by
  rw [pure_and_M]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro full w ok
    exact (rank_iff_word ok).mp (full _ (encode_valid_iff.mpr ok) (encode_pure ok))
  · intro words P v pure
    have eq := encode_decode v pure
    have ok := encode_valid_iff.mp (eq.symm ▸ v)
    exact eq ▸ (rank_iff_word ok).mpr (words _ ok)


end LogicUnity.CrossRepo.RawPointerWords
