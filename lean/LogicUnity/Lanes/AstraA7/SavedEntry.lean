import LogicUnity.Lanes.AstraA7.SavedDown
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}


def key := L.pair 3 4

def Closed (w : Word) := ∀ l∈w, l=key ∨ ∀ i∈names l,7≤ i

/-- An argument starting with B(h,b) has been saved. Its p-th slot is d. -/
def Present (U : Pat) (d : ℕ) : Prop :=
  ∃ V h b w p, 3<h ∧ h<b ∧ (V : Pat).length+1=b ∧ Legal (key::w) ∧ Closed (key::w) ∧
    U=showAt V h b (key::w) ∧ 7≤p ∧ d=addr h b p

variable {d a : ℕ}

theorem prefix_len (ad : U.length+1=b) (h) (w : Word) :
    (showAt U h b w).length+1=b+3+w.length := by
  simp only [showAt,List.length_append,clen];omega

theorem batch_arg (h b p q k : ℕ) :
    arg h b (addr h b q+1) (List.replicate k (.pair p q)) =
      batch (addr h b p) (addr h b q) [] k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_add,append,ih,batch]
    simp [List.replicate_one,arg,letter,cell,rows]

theorem Present.extend (r : Present U d) (ad : U.length+1=a) (da : d<a) (k) :
    Present (past U d a k) a := by
  obtain ⟨V,h,b,w,p,hh,hb,u,s,c,rfl,hp,rfl⟩ := r
  let q := 7+(key::w).length
  have hq : 7≤q := by unfold q;omega
  have eq : addr h b q=a := by
    have := prefix_len u h (key::w)
    unfold addr;rw [if_neg (by omega)];unfold q;omega
  have pq := (mono hb (by omega : 3≤p) (by omega : 3≤q)).mp (show _<addr h b q by rwa [eq])
  refine ⟨V,h,b,w++(.ptr p :: List.replicate k (.pair p q)),q,hh,hb,u,?_,?_,?_,hq,eq.symm⟩
  · change Legal ((key::w)++_)
    intro l hl
    rcases List.mem_append.mp hl with hl|hl
    · exact s _ hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact .inr hp
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
    exact ⟨.inr (.inr hp),pq,.inr hq⟩
  · change Closed ((key::w)++_)
    intro l hl
    rcases List.mem_append.mp hl with hl|hl
    · exact c _ hl
    rcases List.mem_cons.mp hl with rfl|hl
    · right;simp [names,hp]
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
    right;simp [names,hp,hq]
  change _=showAt V h b ((key::w)++_)
  have atQ : b+3+(key::w).length=addr h b q := (prefix_len u h _).symm.trans (ad.trans eq.symm)
  simp only [past,showAt,chunk,append,atQ,arg,letter,batch_arg,
    List.append_assoc,List.singleton_append]
  rw [eq]

theorem turn_two (t : Ready U d a (w++[.ptr p]) 0) (m) : 2≤(turn w p m).length := by
  have ph : 3≤p := by
    rcases t.plain _ (List.mem_append_right _ (List.mem_singleton_self _)) with e|⟨_,u,e⟩
    · contradiction
    cases e;exact u
  have := t.low
  have := t.lt
  have le := (node_run (p:=a+1+(p-2)) (by omega) (tip_basic t).1 m).1
  have u := t.addr
  simp only [run,List.length_append,blen,List.length_singleton] at le
  rw [turn,List.length_append,RawPairWords.blocks_len,List.length_drop]
  have z : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
  have := Nat.mul_le_mul (show 1≤w.length-(p-3) by omega) z
  omega

theorem before_pop (e : Seen ⟨U,d,a,[.root],0⟩) : Present U d := by
  have prev : ∃ x, Down ⟨U,d,a,[.root],0⟩ x ∧ Seen x := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp e with u|t
    · simp [start] at u
    exact Relation.TransGen.head'_iff.mp t
  obtain ⟨X,r,f⟩ := prev
  generalize q : State.mk U d a [.root] 0=Y at r
  cases r with
  | @jump V h b v l k =>
    have e : v=[] ∧ l=.root ∧ k=0 := by
      simp only [jumpTo,State.mk.injEq] at q
      have a := congrArg List.length q.2.2.2.1
      simp at a
      subst v
      simp at q
      exact ⟨rfl,q.2.2.2.1.symm,q.2.2.2.2.symm⟩
    obtain ⟨rfl,rfl,rfl⟩ := e
    have t : Ready V h b [.root] 1 := Seen.ready f
    simp only [jumpTo,State.mk.injEq] at q
    rw [q.1,q.2.1]
    refine ⟨V,h,b,[],7,t.low,t.lt,t.addr,?_,?_,?_,le_rfl,?_⟩
    · simp [Legal,key,legal,slot]
    · simp [Closed]
    · simp [nextU,before,source,batch,cell,rows,showAt,chunk,body,arg,letter,key,addr,List.append_assoc]
    · simp [nextA,name,source,addr]
  | close => simp [closeTo] at q
  | pop m =>
    have := count_eq m
    have : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
    simp at q
    omega
  | point m =>
    have z := turn_two (Seen.ready f) m
    simp at q
    rw [←q.2.2.2] at z
    contradiction

theorem empty_present {x : State} (e : Seen x) : x.w=[] → Present x.U x.a := by
  unfold Seen at e
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => simp [start]
  | head d prev ih =>
    cases d with
    | jump => simp [jumpTo]
    | @close V h b k =>
      have t : Ready V h b [] (k+1) := Seen.ready prev
      exact fun _=>(ih rfl).extend t.addr t.lt (k+1)
    | pop =>
      intro eq
      simp only at eq
      subst_vars
      exact before_pop prev
    | point m =>
      have z := turn_two (Seen.ready prev) m
      intro eq
      simp only at eq
      rw [eq] at z
      contradiction

theorem Present.limit (r : Present U d) (ad : U.length+1=a)
    (v : Valid (U++[pt d a])) (s : Stable (U++[pt d a])) :
    ∃ x : Config, OK x ∧ (∃ w,x.w=key::w) ∧ Closed x.w ∧ code x=U++[pt d a] := by
  obtain ⟨V,h,b,w,p,hh,hb,u,g,c,rfl,hp,rfl⟩ := r
  have eq : showAt V h b ((key::w)++[.ptr p])=showAt V h b (key::w)++[pt (addr h b p) a] := by
    rw [snoc,←prefix_len u h _,ad];rfl
  refine ⟨⟨V,h,b,(key::w)++[L.ptr p]⟩,⟨hh,hb,u,?_,eq.symm ▸ v,eq.symm ▸ s⟩,⟨w++[L.ptr p],rfl⟩,?_,eq⟩
  case refine_2 =>
    intro l hl
    rcases List.mem_append.mp hl with hl|hl
    · exact c _ hl
    obtain rfl := List.mem_singleton.mp hl
    right;simp [names,hp]
  intro l hl
  rcases List.mem_append.mp hl with hl|hl
  · exact g _ hl
  obtain rfl := List.mem_singleton.mp hl
  exact .inr hp

theorem four_state (e : Seen ⟨U,d,a,[],1⟩) :
    ∃ x : Config, OK x ∧ (∃ w,x.w=key::w) ∧ Closed x.w ∧ code x=endFour U d a := by
  have t : Ready U d a [] 1 := e.ready
  have j : Ready (past U d a 1) a (endAt a 1) [] 0 :=
    Seen.ready (Relation.ReflTransGen.head (.close (k:=0)) e)
  obtain ⟨_,v,s⟩ := close j
  have u := t.addr
  have r := (empty_present e rfl).extend t.addr t.lt 1
  have q := r.extend j.addr j.lt 0
  have fit := q.limit (a:=a+3) (by simp [past];omega)
  have eq : endFour U d a=past (past U d a 1) a (endAt a 1) 0++[pt (endAt a 1) (a+3)] := by
    simp [endFour,triple,past,endAt,batch,cell,rows,List.append_assoc]
  rw [eq]
  rw [show endAt (endAt a 1) 0=a+3 by rfl] at v s
  exact fit (by simpa only [batch,List.append_nil] using v) (by simpa only [batch,List.append_nil] using s)


theorem lift_limit {x : Config} {P Q : Pat} (f : OK x) (head : x.w=key::w)
    (eq : code x=P++[pt p i]) (e : rawStep (code x) m=some Q) :
    ∃ y, Next y x ∧ (∃ z,y.w=key::z) ∧ code y=Q := by
  obtain ⟨V,h,b,v⟩ := x
  change v=_ at head
  subst v
  rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
  · have z := congrArg List.getLast? eq
    change (showAt V h b ([]++[key])).getLast?=_ at z
    rw [snoc,List.getLast?_concat,List.getLast?_concat] at z
    simp [key,letter,pt,face] at z
  let W := key::w
  change Fit V h b (W++[l]) at f
  have z := congrArg List.getLast? eq
  change (showAt V h b (W++[l])).getLast?=_ at z
  rw [snoc,List.getLast?_concat,List.getLast?_concat] at z
  cases l with
  | root => simp [letter,rt,pt] at z
  | pair => simp [letter,pt,face] at z
  | ptr a =>
    refine ⟨_,.apply (w:=W) m f.endLetter,?_,?_⟩
    · obtain ⟨v,t⟩ := keep (U:=V) (h:=h) (b:=b) W (.ptr a) m
      exact ⟨w++v,t.symm⟩
    change rawStep (showAt V h b (W++[.ptr a])) m=some Q at e
    rcases f.endLetter with rfl|ha
    · exact Option.some.inj ((shift_eq f m).symm.trans e)
    simp only [code,child,if_neg (show a≠4 by omega)]
    exact Option.some.inj ((repeat_eq f ha m).symm.trans e)

theorem returned (e : Seen ⟨U,d,a,[],1⟩) :
    ∃ x y z, OK x ∧ code x=endFour U d a ∧ Next y x ∧ Next z y ∧ OK z ∧
      (∃ w,z.w=key::w) ∧ code z=U++triple d a++triple d (a+3) := by
  obtain ⟨x,f,⟨w,g⟩,_,eq⟩ := four_state e
  obtain ⟨s,t⟩ := return_copy e
  rw [←eq] at s
  obtain ⟨y,xy,⟨_,gy⟩,ey⟩ := lift_limit f g eq s
  rw [←ey] at t
  obtain ⟨z,yz,hz,ez⟩ := lift_limit (f.step xy) gy ey t
  exact ⟨x,y,z,f,eq,xy,yz,(f.step xy).step yz,hz,ez⟩

#print axioms prefix_len
#print axioms batch_arg
#print axioms Present.extend
#print axioms turn_two
#print axioms before_pop
#print axioms empty_present
#print axioms Present.limit
#print axioms four_state
#print axioms lift_limit
#print axioms returned
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
