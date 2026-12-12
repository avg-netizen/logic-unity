import LogicUnity.Lanes.AstraA7.Frames

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks)
open RawReplicaSweep


variable {a b c i n k p : ℕ} {w : Word} {l : L} {U : Pat}

theorem Plain.left {v : Word} (h : Plain (w++v)) : Plain w :=
  fun _ u=>h _ (List.mem_append_left _ u)

theorem Plain.right {v : Word} (h : Plain (w++v)) : Plain v :=
  fun _ u=>h _ (List.mem_append_right _ u)

theorem Plain.good (h : Plain w) : RawPairWords.Good w := by
  intro l hl
  rcases h _ hl with rfl|⟨_,e,rfl⟩
  · trivial
  exact e

theorem Plain.rep (h : Plain w) (p k : ℕ) : Plain (blocks p w k) := by
  induction k with
  | zero => simp [Plain,blocks]
  | succ k ih =>
    intro l hl
    rcases List.mem_append.mp hl with a|a
    · exact ih _ a
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp a
    rcases h _ hr with rfl|⟨j,e,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨sh p (w.length*k) j,by unfold sh; split <;> omega,rfl⟩

def turn (w : Word) (p m : ℕ) :=
  w.take (p-3) ++ blocks p (w.drop (p-3)) (2^(m+1))

theorem Plain.turn (h : Plain w) (p m : ℕ) : Plain (Frames.turn w p m) := by
  have d : Plain (w.drop (p-3)) := fun _ t=>h _ (List.mem_of_mem_drop t)
  intro r hr
  rcases List.mem_append.mp hr with a|a
  · exact h _ (List.mem_of_mem_take a)
  exact d.rep p _ _ a

private theorem slide (a b c p d : ℕ) (ab : a<b) (bc : b<c) (ph : 3≤p)
    (w : Word) (pl : Plain w) (i : ℕ) (fi : c+(p-2)≤ i) :
    (rows a b c i w).map (mapRow (sh (c+(p-2)) d))=
      rows a b c (i+d) (w.map (ren (sh p d))) := by
  let f := sh (c+(p-2)) d
  have ext (x) (h : x≤c) : f x=x := if_pos (by omega)
  have up (x) (h : c+(p-2)≤x) : f x=x+d := if_neg (by omega)
  have pointer (x) (h : 3≤x) : f (c+(x-2))=c+(sh p d x-2) := by
    unfold f sh;split_ifs <;> omega
  change (rows a b c i w).map (mapRow f)=_
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    have pw : Plain w := fun _ h=>pl _ (by simp [h])
    simp only [rows,List.map_cons,ih pw _ (by omega : c+(p-2)≤ i+1),
      show i+1+d=i+d+1 by omega]
    congr 1
    rcases pl l (by simp) with rfl|⟨x,hx,rfl⟩
    · simp [row,ren,mapRow,ext _ (ab.trans bc).le,ext _ bc.le,ext _ le_rfl,
        up _ fi,up (i+1) (by omega)];omega
    · simp [row,ren,mapRow,ext _ (ab.trans bc).le,ext _ bc.le,ext _ le_rfl,
        up _ fi,up (i+1) (by omega),pointer _ hx];omega

private theorem replicate_rows (ab : a<b) (bc : b<c) (ph : 3≤p) (pl : Plain w) (k : ℕ) :
    copies (c+(p-2)) (rows a b c (c+(p-2)) w) k=
      rows a b c (c+(p-2)) (blocks p w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawTransientClosure.copies,ih,blocks,append,RawPairWords.blocks_len,rlen,
      slide a b c p _ ab bc ph w pl _ le_rfl]

def count (m : ℕ) := 2^(m+1)-1

theorem count_eq (m : ℕ) : count m+1=2^(m+1) := by
  have : 0<2^(m+1) := by positivity
  unfold count;omega

def tip (U : Pat) (a b : ℕ) (w : Word) (l : L) :=
  let Z := run U a b w 0
  Z++[pt (name (b+1) l) (Z.length+1)]

theorem tip_basic (h : Ready U a b (w++[l]) 0) :
    Valid (tip U a b w l) ∧ Stable (tip U a b w l) ∧ case (tip U a b w l)=.limit := by
  have v := M_valid h.v (land h).2
  have z := RawStableSweep.M_stabilizes h.v (land h).2
  refine ⟨v,z,?_⟩
  have ha := h.low
  have lt := h.lt
  have hp : 3≤name (b+1) l := by cases l <;> simp [name] <;> omega
  have e := (node_run hp v 1).2
  change rawStep (tip U a b w l) 1=_ at e
  cases f : case (tip U a b w l) <;> simp [rawStep,f] at e ⊢

private theorem one (U : Pat) (a b : ℕ) (w : Word) :
    run U a b w 0=U++[pt a b]++cell a b (b+1) w := by simp [run,batch]

theorem pop (h : Ready U a b (w++[.root]) 0) (m : ℕ) :
    rawStep (tip U a b w .root) m=some (run U a b w (count m)) ∧
    Ready U a b w (count m) := by
  obtain ⟨v,s,_⟩ := tip_basic h
  have u := h.addr
  have ha := h.low
  have ab := h.lt
  have e : rawStep (tip U a b w .root) m=some (run U a b w (count m)) := by
    erw [(node_run (p:=b+1) (by omega) v m).2,one]
    have len : b+1-1=(U++[pt a b]).length := by simp;omega
    rw [len,List.take_left,List.drop_left,batch_copies ha ab,run,count_eq]
  exact ⟨e,u,ha,ab,h.plain.left,raw_call_valid v e,raw_stable v s ⟨m,e⟩⟩

theorem point (h : Ready U a b (w++[.ptr p]) 0) (ph : 3≤p) (m : ℕ) :
    rawStep (tip U a b w (.ptr p)) m=some (run U a b (turn w p m) 0) ∧
    Ready U a b (turn w p m) 0 := by
  obtain ⟨v,s,_⟩ := tip_basic h
  have u := h.addr
  have ab := h.lt
  let c := b+1
  let K := U++[pt a b]++[face a b c]
  have len : K.length=c := by simp [K,c];omega
  have eq (xs : Word) : run U a b xs 0=K++rows a b c (c+1) xs := by
    simp [K,c,one,cell]
  have e : rawStep (tip U a b w (.ptr p)) m=some (run U a b (turn w p m) 0) := by
    obtain ⟨hi,e⟩ := node_run (p:=c+(p-2)) (by omega) v m
    erw [e,eq,eq]
    rw [eq,List.length_append,len,rlen] at hi
    let X := w.take (p-3)
    let Y := w.drop (p-3)
    have split : rows a b c (c+1) w=rows a b c (c+1) X++rows a b c (c+(p-2)) Y := by
      conv_lhs => rw [←List.take_append_drop (p-3) w]
      rw [append,show c+1+(w.take (p-3)).length=c+(p-2) by rw [List.length_take];omega]
    have adr : c+(p-2)-1=(K++rows a b c (c+1) X).length := by
      rw [List.length_append,len,rlen,show X=w.take (p-3) from rfl,List.length_take];omega
    have pl : Plain Y := fun _ t=>h.plain.left _ (List.mem_of_mem_drop t)
    rw [split,←List.append_assoc,adr,List.take_left,List.drop_left,
      replicate_rows ab (show b<c from Nat.lt_succ_self _) ph pl,List.append_assoc,
      turn,append,show c+1+(w.take (p-3)).length=c+(p-2) by rw [List.length_take];omega]
  exact ⟨e,u,h.low,ab,h.plain.left.turn _ _,raw_call_valid v e,raw_stable v s ⟨m,e⟩⟩

#print axioms Plain.left
#print axioms Plain.right
#print axioms Plain.good
#print axioms Plain.rep
#print axioms Plain.turn
#print axioms count_eq
#print axioms tip_basic
#print axioms pop
#print axioms point
end LogicUnity.Lanes.AstraA7.Resumption.Frames
