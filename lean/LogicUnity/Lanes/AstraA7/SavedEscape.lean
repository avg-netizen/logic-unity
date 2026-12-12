import LogicUnity.Lanes.AstraA7.SavedReturn
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

variable {x y : Config} {a d : ℕ}

abbrev Calls := Relation.ReflTransGen (RawCallOrder.StepR rawStep)

theorem calls (f : OK x) (e : Route y x) : Calls (code y) (code x) := by
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head step r ih =>
    have t := (along f r).1
    cases step with
    | apply m _ => exact ((reflect t).call m).to_reflTransGen.trans ih

theorem spill_reached (e : Seen ⟨U,d,a,[],1⟩) :
    ∃ z, Second z ∧ ∀ m k, Calls (spill z m k) (U++triple d a++triple d (a+3)) := by
  obtain ⟨x,f,⟨_,gx⟩,cl,eq⟩ := four_state e
  obtain ⟨a1,a2⟩ := return_copy e
  rw [←eq] at a1
  obtain ⟨y,xy,⟨_,gy⟩,ey⟩ := lift_limit f gx eq a1
  rw [←ey] at a2
  obtain ⟨t,yt,⟨_,gt⟩,et⟩ := lift_limit (f.step xy) gy ey a2
  have g := (f.step xy).step yt
  obtain ⟨s,r,es⟩ := (singleton g gt).1
  have init : ∃ w,x.w=key::w := ⟨_,gx⟩
  have fs : First s := ⟨x,⟨U,d,a,e,f,init,cl,eq⟩,.tail (.tail r yt) xy,es⟩
  obtain ⟨u,v⟩ := resume fs.ok es
  obtain ⟨z,p,hz⟩ := (singleton (v 0) (l:=.ptr 4) rfl).1
  have sz : Second z := ⟨s,0,fs,p,hz⟩
  obtain ⟨b,c⟩ := at_ptr sz.ok hz
  refine ⟨z,sz,fun m k=>?_⟩
  rw [←et]
  exact ((open_root (c m)).call k).to_reflTransGen.trans
    ((b.call m).to_reflTransGen.trans ((calls (v 0) p).trans
      ((u.call 0).to_reflTransGen.trans (calls g r))))

/-- A translated root records its leading address. A limit looking below that
address invalidates the record until a new translated root is seen. -/
def mark (n : ℕ) (r : R) : ℕ :=
  if r.1.length=5 then r.1.getD 1 0 else
    if r.1.length=6 ∧ fromEnd r.1 3<n then 0 else n

def scan (P : Pat) := P.foldl mark 0

theorem arg_scan (s : Legal w) (i : ℕ) : (arg h b i w).foldl mark b=b := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    have z := s l (by simp)
    have u : mark b (letter h b i l)=b := by
      cases l with
      | root => exact False.elim z
      | pair => rfl
      | ptr p =>
        have hp : p≠3 := by simp [legal] at z;omega
        simp [mark,letter,pt,fromEnd,addr,hp]
    rw [arg,List.foldl_cons,u]
    exact ih (fun x hx=>s x (by simp [hx])) _

theorem code_scan (f : OK x) : scan (code x)=x.b := by
  unfold scan code showAt chunk
  rw [List.foldl_append,List.foldl_append]
  exact arg_scan f.letters _

theorem saved_last (t : h<b) (hh : 3<h) (m : ℕ) :
    ∃ V c, h<c ∧ saved U h b [] m=V++body h c ∧ last b [] m=c+3 := by
  have z : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
  have := count_eq m
  obtain ⟨k,e⟩ : ∃ k,count m=k+1 := ⟨count m-1,by omega⟩
  refine ⟨U++copies b (chunk h b []) k,b+3*k,by omega,?_,?_⟩
  · rw [saved,e,RawTransientClosure.copies,whole (H:=h) (h:=h) (b:=b)
      (f:=sh b ((chunk h b []).length*k)) (k:=(chunk h b []).length*k)
      (by simp [Legal]) (by intros;unfold sh;split <;> omega)
      (if_pos t) (fun _ hx=>if_neg (not_lt.mpr hx)),clen]
    simp [chunk,arg,List.append_assoc]
  simp [last,e,Nat.mul_succ,Nat.add_assoc]

theorem scan_batch (k : ℕ) : (batch h b [] k).foldl mark n=n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [batch,List.foldl_append,ih];rfl

theorem spill_outside (t : Second x) (m k) (f : OK y) : spill x m k ≠ code y := by
  obtain ⟨V,c,hc,e,_⟩ := saved_last (U:=x.U) t.ok.lt t.ok.pos m
  have z : scan (spill x m k)=0 := by
    unfold scan spill run
    rw [List.foldl_append,scan_batch,e,List.foldl_append,List.foldl_append]
    change mark c (pt x.h _)=0
    simp [mark,pt,fromEnd,hc]
  intro u
  rw [u,code_scan f] at z
  have := f.pos
  have := f.lt
  omega


theorem inhabited_boundary : ∃ U d a, Seen ⟨U,d,a,[],1⟩ := by
  suffices ∀ x, Acc Down x → Seen x → ∃ U d a, Seen ⟨U,d,a,[],1⟩ from
    this start (Frames.accessible (RawPairWords.good_accessible _ initial.1.plain.good)) .refl
  intro x ax
  induction ax with
  | intro x _ ih =>
    intro e
    obtain ⟨U,h,b,w,k⟩ := x
    rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
    · cases k with
      | zero =>
        obtain ⟨V,d,u,_⟩ := last_step e
        exact ⟨_,_,_,u⟩
      | succ k => exact ih _ .close (.head .close e)
    cases k with
    | succ k => exact ih _ .jump (.head .jump e)
    | zero =>
      have f : Ready U h b (w++[l]) 0 := e.ready
      rcases f.plain _ (List.mem_append_right _ (List.mem_singleton_self _)) with rfl|⟨_,_,rfl⟩
      · exact ih _ (.pop 0) (.head (.pop 0) e)
      exact ih _ (.point 0) (.head (.point 0) e)

private theorem two {P Q : Pat} (e : moves 2 P=some Q) : Calls Q P := by
  rw [moves] at e
  split at e
  · rename_i c
    obtain ⟨Y,ma,t⟩ := Option.bind_eq_some_iff.mp e
    rw [moves] at t
    split at t
    · rename_i d
      obtain ⟨Z,mb,u⟩ := Option.bind_eq_some_iff.mp t
      change some Z=some Q at u
      obtain rfl := Option.some.inj u
      exact Relation.ReflTransGen.head (b:=Y) ⟨0,by simp [rawStep,d,mb]⟩ (.single ⟨0,by simp [rawStep,c,ma]⟩)
    contradiction
  contradiction

def doubles (U : Pat) (d a : ℕ) := U++triple d a++triple d (a+3)

theorem double_call (r : Ready U d a [] 1) :
    Calls (doubles U d a) (run U d a [] 1) := by
  let P := endFour U d a
  let Q := U++triple d a++[pt a (a+3)]
  let Y := doubles U d a
  have j : Ready (past U d a 1) a (endAt a 1) [] 0 :=
    FitsState.step (x:=⟨U,d,a,[],1⟩) r (.close (k:=0))
  have v : Valid P := by
    simpa [P,endFour,triple,past,endAt,run,batch,rows,cell,List.append_assoc] using (close j).2.1
  have path : Calls P (run U d a [] 1) := by
    have a1 : Calls (run (past U d a 1) a (endAt a 1) [] 0) (run U d a [] 1) := two (close r).1
    refine Relation.ReflTransGen.trans ?_ a1
    simpa [P,endFour,triple,past,endAt,run,batch,rows,cell,List.append_assoc] using two (close j).1
  have low := r.low
  have ld := r.lt
  have addr := r.addr
  have e : rawStep P 0=some Q := by
    have s := (node_run (p:=a+2) (by omega) v 0).2
    have x : U++triple d a=U++[pt d a,face d a (a+1)]++[pt a (a+2)] := by simp [triple]
    erw [s,x,show a+2-1=(U++[pt d a,face d a (a+1)]).length by simp;omega,
      List.take_left,List.drop_left,show 2^(0+1)=1+1 from rfl,
      RawTransientClosure.copies,copies_one]
    simp [Q,triple,mapRow,pt,sh,show 0<a+2 by omega,show 1<a+2 by omega,show 2<a+2 by omega]
  refine Relation.ReflTransGen.head (b:=Q) ⟨0,?_⟩ (.head ⟨0,e⟩ path)
  change rawStep Q 0=some Y
  have z := raw_call_valid v e
  have s := (node_run (p:=a) (by omega) z 0).2
  erw [s,show a-1=U.length by omega,List.take_left,List.drop_left,show 2^(0+1)=1+1 from rfl,
    RawTransientClosure.copies,copies_one]
  simp [Y,doubles,triple,mapRow,pt,face,sh,show 0<a by omega,show 1<a by omega,
    show 2<a by omega,show 3<a by omega,ld,List.append_assoc,Nat.add_assoc]

def escaped (x : Config) := doubles (saved x.U x.h x.b [] 0) x.h (last x.b [] 0)

theorem next_escape (t : Second x) :
    Calls (escaped x) (spill x 0 0) ∧
    (∀ y, OK y → escaped x ≠ code y) ∧
    (∀ y, FitsState y → escaped x ≠ tape y) ∧
    (∀ V d a w l, escaped x ≠ tip V d a w l) ∧
    (∀ V d a, escaped x ≠ boundary V d a) := by
  have z := t.ok
  have p := (at_ptr z (by obtain ⟨_,_,_,_,u⟩ := t;exact u)).2 0
  have v := (open_root p).post p.v p.s 0
  refine ⟨double_call (a:=last x.b [] 0) (d:=x.h) (U:=saved x.U x.h x.b [] 0)
    ⟨p.atU,p.pos,p.lt,by simp [Plain],v.1,v.2⟩,?_,outside _ _ _⟩
  intro y f u
  obtain ⟨V,c,hc,e,_⟩ := saved_last (U:=x.U) z.lt z.pos 0
  have q : scan (escaped x)=0 := by
    unfold scan escaped doubles
    rw [e,List.foldl_append,List.foldl_append,List.foldl_append]
    change ((triple x.h _).foldl mark c |> fun n=>(triple x.h _).foldl mark n)=0
    simp [triple,mark,pt,face,fromEnd,hc]
  rw [u,code_scan f] at q
  have := f.lt
  omega

#print axioms calls
#print axioms spill_reached
#print axioms arg_scan
#print axioms code_scan
#print axioms saved_last
#print axioms scan_batch
#print axioms spill_outside
#print axioms inhabited_boundary
#print axioms double_call
#print axioms next_escape
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
