import LogicUnity.Lanes.AstraA7.OrbitAnchorExtensions

/-! Run the finite-stack interpreter over reflected
predecessor anchors. Its inductive Red rules keep
the actual marked-world witnesses at every level,
including when an inner read restarts a higher layer. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 finish_last)
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}
variable {l o : Site} {z : Deck} {L : List ℕ}

/-- Turn an actual branch in any realizing history into one proof at that site. -/
theorem ready_step
    (step : ∀ V : Pat,l.real V → V.length+1=l.c → Valid (V++S) → Stable (V++S) →
      ∃ q,Branch (V++S) q ∧ ∀ m,∃ E,q m=V++E ∧ AnchorRich l E) :
    Ready l S := by
  cases l with
  | start =>
    intro v s
    obtain ⟨_,br,a⟩ := step firstRow trivial rfl v s
    apply br.iff_rank.mpr
    intro m
    obtain ⟨E,e,k⟩ := a m
    obtain ⟨w,t⟩ := br.post v s m
    rw [e] at w t ⊢
    exact k.get.ready w t
  | up z =>
    intro D eq d
    apply Red.step
    intro U ctx ad v s
    rw [←List.append_assoc] at v s
    obtain ⟨_,br,a⟩ := step (U++D) ⟨U,D,ctx,ad,eq,d,List.prefix_refl _⟩
      (by change _=z.c;rw [List.length_append];omega) v s
    apply single _ (by rw [←List.append_assoc];exact br)
    intro m
    obtain ⟨E,e,k⟩ := a m
    exact ⟨_,by rw [e,List.append_assoc],k.stem.get d eq⟩

/-- Stack of live aims, following A9 StackAction, now over moving sites. -/
abbrev Env := Site → List ℕ → Pat → Prop
variable {K : Env}

def Allows (K : Env) (l : Site) (L : List ℕ) (i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ o f,Across l o f → Tail i f → o.c<f i → (∀ a∈L,f a<f i) →
    ∀ S : Pat,o.c+S.length=f i → K o (L.map f) S → AnchorSound o (S++tr f T)

def push (K : Env) : Env
  | l,i::L,S => l.c< i ∧ (∀ a∈L,a< i) ∧ ∃ A B,S=A++B ∧ l.c+A.length=i ∧
      K l L A ∧ Allows K l L i B
  | _,[],_ => False

def levels : ℕ → Env
  | 0 => fun l L S=>L=[] ∧ AnchorRich l S
  | n+1 => push (levels n)

abbrev Layer := Allows (levels 0)

theorem Allows.map (q : Allows K l L i T) (a : Across l o f) (t : Tail i f) :
    Allows K o (L.map f) (f i) (tr f T) := by
  refine ⟨by simpa using q.1,fun m g r u h low=>?_⟩
  rw [tr_comp,List.map_map]
  exact q.2 _ _ (a.comp r) (t.comp u) h fun _ e=>low _ (List.mem_map_of_mem e)

theorem Allows.apply (q : Allows K l L i T) (ci : l.c< i) (low : ∀ a∈L,a< i)
    (ad : l.c+S.length=i) (k : K l L S) : AnchorSound l (S++T) := by
  simpa using q.2 l id (.fixed _ fun _ _=>rfl) ⟨le_rfl,by simp⟩ ci low S ad (by simpa using k)

theorem Allows.join (q : Allows (push K) l (i::L) j E)
    (s : Allows K l L i T) (ad : i+T.length=j) : Allows K l L i (T++E) := by
  have := s.1
  refine ⟨by simp;omega,fun o f a t h low S e k=>?_⟩
  rw [tr_add,←List.append_assoc]
  have u : f i+T.length=f j := by rw [←t.add,ad]
  exact q.2 _ _ a (t.after (by omega)) (by omega)
    (by intro x m;rcases List.mem_cons.mp m with rfl|m;omega;have := low _ m;omega)
    _ (by rw [List.length_append,tr_len];omega)
    ⟨h,by simpa using low,_,_,rfl,e,k,s.map a t⟩

theorem Allows.more (q : Allows (levels n) l L i T) (ad : l.c+S.length=i) (k : levels n l L S) :
    levels n l L (S++T) := by
  cases n with
  | zero =>
    obtain ⟨rfl,r⟩ := k
    refine ⟨rfl,fun o f a t=>?_⟩
    rw [tr_add]
    have u : o.c+S.length=f i := by rw [←a.c,←t.add,ad]
    exact q.2 _ _ a (t.after (by omega)) (by have := r.pos;omega)
      (by simp) _ (by rw [tr_len,u]) ⟨rfl,r.map a t⟩
  | succ n =>
    cases L with
    | nil => exact False.elim k
    | cons c L =>
      obtain ⟨h,b,A,B,rfl,e,y,s⟩ := k
      exact ⟨h,b,A,B++T,List.append_assoc ..,e,y,q.join s (by rw [List.length_append] at ad;omega)⟩

theorem levels.rich (k : levels n l L S) : AnchorRich l S := by
  induction n generalizing L S with
  | zero => exact k.2
  | succ n ih =>
    cases L with
    | nil => exact False.elim k
    | cons i L =>
      obtain ⟨_,_,_,_,rfl,e,y,s⟩ := k
      exact ih (s.more e y)

theorem Allows.slide (q : Allows K l L i T) (ci : l.c< i) (low : ∀ a∈L,a< i) (d) :
    Allows K l L (i+d) (tr (sh i d) T) := by
  have a := q.map (Across.fixed l (f:=sh i d) fun _ h=>if_pos (h.trans_lt ci)) (Tail.shift i d)
  have e : L.map (sh i d)=L :=
    (List.map_congr_left (g:=id) fun x m=>if_pos (low x m)).trans (List.map_id L)
  rwa [e,show sh i d i=i+d from if_neg (by omega)] at a

structure Usable (K : Env) : Prop where
  rich : ∀ {l L S},K l L S → AnchorRich l S
  close : ∀ {l L S i T},Allows K l L i T → l.c+S.length=i → K l L S → K l L (S++T)

theorem levels_usable (n) : Usable (levels n) :=
  ⟨fun k=>levels.rich k,fun q e k=>q.more e k⟩

theorem Usable.push (u : Usable K) : Usable (Anchored.push K) := by
  constructor
  · intro l L S y
    cases L with
    | nil => exact False.elim y
    | cons c L =>
      obtain ⟨_,_,_,_,rfl,e,t,q⟩ := y
      exact u.rich (u.close q e t)
  intro l L S i T q ad k
  cases L with
  | nil => exact False.elim k
  | cons c L =>
    obtain ⟨h,b,A,B,rfl,e,y,s⟩ := k
    exact ⟨h,b,A,B++T,List.append_assoc ..,e,y,q.join s (by rw [List.length_append] at ad;omega)⟩

theorem Allows.repeat (u : Usable K) (q : Allows K l L i T) (ci : l.c< i) (low : ∀ a∈L,a< i)
    (ad : l.c+S.length=i) (k : K l L S) (m) : K l L (S++copies i T m) := by
  induction m with
  | zero => simpa [RawTransientClosure.copies] using k
  | succ m ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact u.close (q.slide ci low _) (by rw [List.length_append,copies_len];omega) ih

def Attach : Check arena := fun (l : Site) i j E =>
  ∀ K : Env,Usable K → ∀ L (S T : Pat),l.c< i → (∀ a∈L,a< i) → l.c+S.length=i → i+T.length=j →
    K l L S → Allows K l L i T → Ready l (S++T++E)

theorem Allows.extend (ok : Usable K) (q : Allows K l L i T) (u : Moves arena Attach l i j E)
    (ad : i+T.length=j) : Allows K l L i (T++E) := by
  have := q.1
  refine ⟨by simp;omega,fun o f a t hi low S eq y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have e : f i+(tr f T).length=f j := by rw [tr_len,←t.add,ad]
  have ij : f i<f j := by rw [tr_len] at e;omega
  have r := u.map (show Map arena l o i j f from ⟨t.after (by omega),a,hi,ij⟩)
  have z := q.2 _ _ a t hi low _ eq y
  have bc := o.ord.2.1
  refine ⟨z.anchor.append _,r.avoid hi ij z.safe (by omega) (site_free o),
    ?_,(r.get hi ij).2 K ok _ _ _ hi (by simpa using low) eq e y (q.map a t)⟩
  intro t ht su
  rcases List.mem_append.mp ht with x|x
  · exact z.high _ x su
  exact (hi.trans ij).le.trans (((r.get hi ij).1 _ x).2 su)

theorem Allows.many (ok : Usable K) (q : Allows K l L i T) (u : Moves arena Attach l i j E)
    (ad : i+T.length=j) (ci : l.c< i) (k) : Allows K l L i (T++copies j E k) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend ok (u.slide ci (by have := q.1;omega) _) (by rw [List.length_append,copies_len];omega)

theorem attach_rules : Rules arena Attach := by
  constructor
  · intro l i j K ok L S T hi low eq ad y q
    change Site at l
    apply ready_step
    intro V _ b v _
    rw [←List.append_assoc,←List.append_assoc V] at v
    have u := read (D:=T) (U:=V++S) (i:=j) (l.ord.2.2.trans_lt hi)
      (by rw [List.length_append];omega) (by rwa [←List.append_assoc])
    refine ⟨_,by simpa only [List.append_assoc] using u,fun m=>?_⟩
    exact ⟨_,rfl,ok.rich (q.repeat ok hi low eq y _)⟩
  intro l i j E e K ok L S T hi low eq ad y q
  change Site at l
  apply ready_step
  intro V ctx b v s
  rw [←List.append_assoc] at v s
  obtain ⟨p,r,k⟩ := e _ (arena_per l _ _ ctx (List.prefix_append ..))
    (by simp only [List.length_append];omega) v s
  refine ⟨p,by rw [←List.append_assoc];exact r,fun m=>?_⟩
  obtain ⟨F,u,a,z⟩ := k m
  exact ⟨_,by rw [a];simp only [List.append_assoc],ok.rich (ok.close (q.many ok z ad hi (u+1)) eq y)⟩

theorem Allows.child (ok : Usable K) (q : Allows K l L i T) (u : Block arena l i j E)
    (ad : i+T.length=j) : Allows K l L i (T++E) :=
  q.extend ok ⟨u.1,fun _ _ a=>⟨(u.2 _ _ a).1,(u.2 _ _ a).2 _ attach_rules⟩⟩ ad

theorem levels.receive (y : levels n l L S) (m : i∈L) (eq : l.c+S.length=j)
    (u : Block arena l i j E) : AnchorRich l (S++E) := by
  induction n generalizing L with
  | zero => rw [y.1] at m;contradiction
  | succ n ih =>
    cases L with
    | nil => exact False.elim y
    | cons c L =>
      obtain ⟨_,_,A,B,rfl,e,t,q⟩ := y
      rcases List.mem_cons.mp m with rfl|m
      · rw [List.append_assoc]
        exact ((q.child (levels_usable _) u (by rw [List.length_append] at eq;omega)).more e t).rich
      exact ih (q.more e t) m

theorem ready_internal (q : AnchorRich l S) (lo : 2≤cutLo t)
    (next : ∀ V : Pat,V.length+1=l.c → Valid (V++S++[t]) → Stable (V++S++[t]) →
      Raw.case (V++S++[t])=.M → ∃ E,M (V++S++[t])=some (V++E) ∧ AnchorRich l E) :
    Ready l (S++[t]) := by
  apply ready_step
  intro V _ ad v s
  rw [←List.append_assoc] at v s ⊢
  have sz : 2≤(V++S).length := by
    rw [List.length_append];have := l.ord.2.2;have := q.pos;omega
  by_cases cp : copied (V++S++[t])=none
  · have ca : Raw.case (V++S++[t])=.del := by
      rw [Raw.case,if_neg (by rw [List.length_append,List.length_singleton];omega),if_pos cp]
    have e : StepR rawStep (V++S) (V++S++[t]) := ⟨0,by rw [rawStep,ca];simp⟩
    refine ⟨fun _=>V++S,⟨fun _=>.single e,?_⟩,fun _=>⟨_,rfl,q⟩⟩
    rw [forall_const]
    refine ⟨RawLiteralReach.Reaches.ranked (.single e),?_⟩
    rintro ⟨α,r⟩
    exact ⟨α,.del ca (by simpa using r)⟩
  have w := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) sz)
    (List.prefix_append ..)
  have ca := can_move (rowAt_last v) lo w cp
  obtain ⟨E,m,r⟩ := next V ad v s ca
  exact ⟨fun _=>V++E,⟨fun _=>.single ⟨0,by erw [rawStep,ca];exact m⟩,
    by rw [forall_const];exact transRank ca m⟩,fun _=>⟨_,rfl,r⟩⟩

theorem levels.source (y : levels n l L S) (m : i∈L) :
    l.c< i ∧ ∃ A,A <+: S ∧ l.c+A.length=i ∧ AnchorRich l A := by
  induction n generalizing L S with
  | zero => rw [y.1] at m;contradiction
  | succ n ih =>
    cases L with
    | nil => exact False.elim y
    | cons c L =>
      obtain ⟨h,_,A,B,rfl,e,t,q⟩ := y
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨h,A,List.prefix_append ..,e,t.rich⟩
      exact ih (q.more e t) m

/-- Expose a block at k aiming at j. The next row may depend on
the whole saved block. -/
def Bound (n : ℕ) : Env
  | l,k::j::L,S => l.c<k ∧ (∀ a∈j::L,a<k) ∧ ∃ A D,S=A++D ∧ l.c+A.length=k ∧
      levels n l (j::L) A ∧ Block arena l j k D
  | _,_,_ => False

theorem Allows.bind (q : Allows (Bound n) l (k::j::L) i T)
    (d : Block arena l j k D) (ad : k+D.length=i) :
    Allows (levels n) l (j::L) k (D++T) := by
  have := d.1
  refine ⟨by simp;omega,fun o f a t h low S e y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have u : f k+D.length=f i := by rw [←t.add,ad]
  have hj := (levels.source y (show f j∈(j::L).map f by simp)).1
  have jk := low _ (List.mem_cons_self ..)
  have r := d.map (show Map arena l o j k f from ⟨t,a,hj,jk⟩)
  exact q.2 _ _ a (t.after (by omega)) (by omega)
    (by intro x m;rcases List.mem_cons.mp m with rfl|m;omega;have := low _ m;omega)
    _ (by rw [List.length_append,tr_len];omega)
    ⟨h,by simpa using low,_,_,rfl,e,y,r⟩

theorem bound_usable (n) : Usable (push (Bound n)) := by
  constructor
  · intro l L S y
    cases L with
    | nil => exact False.elim y
    | cons i L =>
      obtain ⟨_,_,_,_,rfl,e,t,q⟩ := y
      match L with
      | [] | [_] => exact False.elim t
      | k::j::L =>
        obtain ⟨_,_,A,D,rfl,d,k',z⟩ := t
        rw [List.append_assoc]
        exact ((q.bind z (by rw [List.length_append] at e;omega)).more d k').rich
  intro l L S i T q ad k
  cases L with
  | nil => exact False.elim k
  | cons c L =>
    obtain ⟨h,b,A,B,rfl,e,y,s⟩ := k
    exact ⟨h,b,A,B++T,List.append_assoc ..,e,y,q.join s (by rw [List.length_append] at ad;omega)⟩

theorem Bound.extend (y : Bound n l (k::j::L) S) (ad : l.c+S.length=i)
    (q : Allows (Bound n) l (k::j::L) i T) : AnchorRich l (S++T) := by
  obtain ⟨_,_,A,D,rfl,d,k',z⟩ := y
  rw [List.append_assoc]
  exact ((q.bind z (by rw [List.length_append] at ad;omega)).more d k').rich

theorem Bound.rich (y : Bound n l (k::j::L) S) : AnchorRich l S := by
  obtain ⟨_,_,A,D,rfl,d,k',z⟩ := y
  exact k'.receive (by simp) d z

theorem double_sound (r : Double l i j k m t) (y : Bound n l (k::j::L) S)
    (ad : l.c+S.length=m) (mem : i∈j::L) : AnchorSound l (S++[t]) := by
  have q := y.rich
  obtain ⟨_,low,A,D,rfl,d,u,z⟩ := y
  obtain ⟨ci,B,pre,e,p⟩ := u.source mem
  have jk := low j (by simp)
  have km : k+D.length=m := by rw [List.length_append] at ad;omega
  have kn : k<m := by have := z.1;omega
  have ij : i≤j := by rcases r with ⟨rfl,_⟩|⟨h,_⟩ <;> omega
  have a := q.get
  have hb := l.ord.1
  have bc := l.ord.2.1
  refine ⟨a.anchor.append _,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact a.safe x h
    obtain rfl := List.mem_singleton.mp h
    rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [capRow,faceRow,suitable,gapHi] <;> omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact a.high x h
    obtain rfl := List.mem_singleton.mp h
    rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [capRow,faceRow,suitable,gapHi];omega
  apply ready_internal q (by rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact l.ord.2.2)
  intro V sz v s ca
  have a := r.call_of_high ci jk kn p.get.high sz e (P:=V++(A++D))
    ((List.prefix_append_right_inj _).mpr (pre.trans (List.prefix_append ..))) v s ca
  exact ⟨_,by rw [a];simp only [List.append_assoc],
    u.receive (by simp) d (p.replay (by omega) jk z km)⟩

theorem cap (l : Site) (n i k m L) :
    Allows (Bound n) l (k::i::L) m [capRow l i k m] := by
  refine ⟨by simp,fun o f a t _ _ S e y=>?_⟩
  rw [show tr f [capRow l i k m]=[capRow o (f i) (f k) (f m)] by
    simp [tr,capRow,mapRow,a.h,a.b,a.c,t.add]]
  exact double_sound (Or.inl ⟨rfl,rfl⟩) y e (by simp)

theorem face_action (l : Site) (n i j k m L) :
    Allows (Bound n) l (k::j::i::L) m [faceRow l i j k m] := by
  refine ⟨by simp,fun o f a t _ _ S e y=>?_⟩
  rw [show tr f [faceRow l i j k m]=[faceRow o (f i) (f j) (f k) (f m)] by
    simp [tr,faceRow,mapRow,a.h,a.b,a.c,t.add]]
  have ij : f i<f j := by
    obtain ⟨_,_,_,_,_,_,v,_⟩ := y
    cases n with
    | zero => exact False.elim (by have := v.1;contradiction)
    | succ n => exact v.2.1 _ (by simp)
  exact double_sound (Or.inr ⟨ij,rfl⟩) y e (by simp)

theorem read_cap (l : Site) (n i k L) :
    Allows (levels n) l (i::L) k [rowNode l i k,capRow l i k (k+1)] :=
  (cap l n i k (k+1) L).bind (site_node l i k) rfl

theorem root_sound (q : AnchorRich l S) (ad : l.c+S.length=i) :
    AnchorSound l (S++[rowRoot l i]) := by
  cases l with
  | up e => exact anchored_root_sound q ad
  | start =>
    have a := q.get
    refine ⟨a.anchor.append _,?_,?_,?_⟩
    · intro t mt
      rcases List.mem_append.mp mt with yes|yes
      · exact a.safe t yes
      obtain rfl := List.mem_singleton.mp yes
      simp [rowRoot,translated,row,Site.h,Site.b,Site.c,suitable,gapHi]
      omega
    · intro t mt good
      rcases List.mem_append.mp mt with yes|yes
      · exact a.high t yes good
      obtain rfl := List.mem_singleton.mp yes
      exact le_rfl
    intro v s
    rw [←List.append_assoc] at v s ⊢
    have pre : base <+: firstRow++S :=
      List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
        (by have pos := q.pos; simp only [List.length_append,show base.length=2 from rfl,show firstRow.length=1 from rfl];omega)
    obtain ⟨α,r⟩ := a.ready (v.prefix pre (List.prefix_append ..))
      (stable_prefix v s (List.prefix_append ..))
    have e : Raw.case (firstRow++S++[rowRoot .start i])=.successor := by
      obtain ⟨_,e⟩ := pre
      rw [←e,show rowRoot .start i=nodeRow 0 i by rfl,case_node];rfl
    exact ⟨_,.succ e (by simpa using r)⟩

theorem root (l : Site) (n L i) : Allows (levels n) l L i [rowRoot l i] := by
  refine ⟨by simp,fun o f a t _ _ S e y=>?_⟩
  rw [show tr f [rowRoot l i]=[rowRoot o (f i)] by
    simp [tr,rowRoot,translated,row,mapRow,a.h,a.b,a.c,t.add]]
  exact root_sound y.rich e

theorem pair (l : Site) (n L i) : Allows (levels n) l L i (duo l i) := by
  refine ⟨by simp [duo],fun o f a t hi _ S e y=>?_⟩
  have q := y.rich
  obtain ⟨hb,bc,hc⟩ := o.ord
  rw [show tr f (duo l i)=[rowRoot o (f i)]++[Stages.pair o.c (f i) (f i+1)] by
    simp [tr,duo,rowRoot,translated,row,Stages.pair,mapRow,a.h,a.b,a.c,t.add,
      (t.after (show i≤ i+1 by omega)).add],←List.append_assoc]
  have r := ((root o n _ _).more e y).rich
  have h := r.get
  refine ⟨h.anchor.append _,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact h.safe x m
    obtain rfl := List.mem_singleton.mp m
    simp [Stages.pair,suitable];omega
  · intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact h.high x m
    obtain rfl := List.mem_singleton.mp m
    simp [Stages.pair,suitable]
  apply ready_internal r (by change 2≤f i;omega)
  intro V sz v s _
  have ad : (V++S).length+1=f i := by rw [List.length_append];omega
  have pred : predecessor (V++S) o.c=o.b := q.get.anchor.predecessor sz
  have u := (read_cap o (n+1) (f i) (f i+1) (L.map f)).join (root o n _ _) rfl
  refine ⟨_,?_,(u.more e y).rich⟩
  rw [←List.append_assoc V] at v s
  have ma := finish_last (stable_prefix v s (List.prefix_append ..)) (pair_copy hb bc hi hc ad)
    (by simp [suitable,w5]) (B:=[w6 o.h o.b o.c (f i) (f i+1),w7 o.h o.b o.c (f i)])
    (by erw [pair_complete_using_predecessor pred bc hi hc ad,AstraA9.frame,List.append_assoc (_++[_])];rfl)
  simp only [List.append_assoc] at ma ⊢;exact ma

def OnMark : Check anchorMarked := fun (x : Mark) i j E =>
  ∀ S T : Pat,x.aim< i → x.site.c+S.length=i → i+T.length=j →
    levels 1 x.site [x.aim] S → Allows (levels 1) x.site [x.aim] i T →
      Ready x.site (S++T++E)

variable {x : Mark}

theorem mark_extend (q : Allows (levels 1) x.site [x.aim] i T)
    (u : Moves anchorMarked OnMark x i j E) (ad : i+T.length=j) :
    Allows (levels 1) x.site [x.aim] i (T++E) := by
  have := q.1
  refine ⟨by simp;omega,fun o f a t hi low S eq y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have e : f i+(tr f T).length=f j := by rw [tr_len,←t.add,ad]
  have ij : f i<f j := by rw [tr_len] at e;omega
  let m : Mark := ⟨o,f x.aim,y.1⟩
  have lt := low _ (List.mem_singleton_self _)
  have r := u.map (show Map anchorMarked x m i j f from ⟨t.after (by omega),⟨a,rfl⟩,lt,ij⟩)
  have z := q.2 _ _ a t hi low _ eq y
  have bc := o.ord.2.1
  refine ⟨z.anchor.append _,r.avoid lt ij z.safe (by omega) (marked_free m),
    ?_,(r.get lt ij).2 _ _ lt eq e y (q.map a t)⟩
  intro t ht su
  rcases List.mem_append.mp ht with u|u
  · exact z.high _ u su
  exact (hi.trans ij).le.trans (((r.get lt ij).1 _ u).2 su)

theorem mark_many (q : Allows (levels 1) x.site [x.aim] i T)
    (u : Moves anchorMarked OnMark x i j E) (ad : i+T.length=j) (hi : x.aim< i) (k) :
    Allows (levels 1) x.site [x.aim] i (T++copies j E k) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact mark_extend ih (u.slide hi (by have := q.1;omega) _)
      (by rw [List.length_append,copies_len];omega)

theorem mark_rules : Rules anchorMarked OnMark := by
  constructor
  · intro x i j S T hi eq ad y q
    change Mark at x
    apply ready_step
    intro V _ b v _
    rw [←List.append_assoc,←List.append_assoc V] at v
    have u := read (D:=T) (U:=V++S) (i:=j) ((anchorMarked.high x).trans_lt hi)
      (by rw [List.length_append];omega) (by rwa [←List.append_assoc])
    refine ⟨_,by simpa only [List.append_assoc] using u,fun m=>?_⟩
    exact ⟨_,rfl,(q.repeat (levels_usable _) (x.lt.trans hi) (by simpa) eq y _).rich⟩
  intro x i j E e S T hi eq ad y q
  change Mark at x
  apply ready_step
  intro V ctx b v s
  rw [←List.append_assoc] at v s
  have ctx' : AnchorMark.real x (V++(S++T)) := by
    obtain ⟨_,_,A,B,rfl,sz,g,_⟩ := y
    exact ⟨V,A,ctx,b,sz,g.rich,by rw [List.append_assoc,←List.append_assoc];exact List.prefix_append ..⟩
  obtain ⟨p,r,k⟩ := e _ ctx' (by simp only [List.length_append];omega) v s
  refine ⟨p,by rw [←List.append_assoc];exact r,fun m=>?_⟩
  obtain ⟨F,u,a,z⟩ := k m
  exact ⟨_,by rw [a];simp only [List.append_assoc],((mark_many q z ad hi (u+1)).more eq y).rich⟩

theorem mark_child (q : Allows (levels 1) x.site [x.aim] i T)
    (u : Block anchorMarked x i j E) (ad : i+T.length=j) :
    Allows (levels 1) x.site [x.aim] i (T++E) :=
  mark_extend q ⟨u.1,fun _ _ a=>⟨(u.2 _ _ a).1,(u.2 _ _ a).2 _ mark_rules⟩⟩ ad

#print axioms double_sound
#print axioms pair
#print axioms mark_child
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
