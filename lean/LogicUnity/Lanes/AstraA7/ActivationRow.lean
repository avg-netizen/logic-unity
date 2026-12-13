import LogicUnity.Lanes.AstraA7.ActivationCut

/-! Keep the translated root as the base of a segment. Children are
full transformations. Local operations use slot 7 for the public name
independently of the width of the parent. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
open Tree
variable {h b c d m n p q i : ℕ} {U V W D E F P : Pat} {w v : Word} {l : L}
open Plan
variable {t u x y : Plan}

variable {k j : ℕ}

inductive Segment (h b c : ℕ) : Plan → ℕ → Pat → Prop
  | base {i : ℕ} : Segment h b c single i [translated h b c i]
  | child {t u : Plan} {i : ℕ} {D E : Pat} :
      Segment h b c t i D → Shape u i (i+D.length) (i+D.length) E →
      Segment h b c (.child t u) i (D++E)
  | resume {t : Plan} {i k : ℕ} {D : Pat} {w : Word} :
      Segment h b c t i D → D.length=k+1 → Near k w → w≠[] →
      Segment h b c (.localW t (word (k+4) w)) i (narrow k i D w)

theorem Segment.acc (a : Segment h b c t i D) : Acc Fall t := by
  induction a with
  | base => exact single_acc
  | child _ r ih => exact child_acc ih r.acc
  | resume _ _ s _ ih => exact localW_acc ih (script_word_acc s.legal _)

theorem Segment.pos (a : Segment h b c t i D) : 0<D.length := by
  induction a with
  | base => simp
  | child _ _ ih => rw [List.length_append];omega
  | resume _ l _ _ _ => rw [narrow,List.length_append];omega

theorem Segment.shift (a : Segment h b c t i D) (hb : h<b) (bc : b<c)
    (ci : c< i) (hi : 8≤ i) (d) :
    Segment h b c t (i+d) (D.map (mapRow (sh i d))) := by
  induction a with
  | @base i =>
    have eq : ([translated h b c i] : Pat).map (mapRow (sh i d))=[translated h b c (i+d)] := by
      simp [translated,row,mapRow,sh,ci,show h< i by omega,show b< i by omega]
      omega
    rw [eq]; exact .base
  | @child t u i D E a r ih =>
    rw [List.map_append]
    apply Segment.child (ih ci hi)
    have g := r.map (f:=sh i d) (d:=d) (by intros;unfold sh;split <;> omega)
      (by intros;unfold sh;split <;> omega) (by omega)
    rw [show sh i d i=i+d from if_neg (by omega),
      show sh i d (i+D.length)=i+D.length+d from if_neg (by omega)] at g
    rw [List.length_map,Nat.add_right_comm]
    exact g
  | @resume t i k D w a l s ne ih =>
    rw [narrow_map (d:=d) (f:=sh i d) (by intros;unfold sh;split <;> omega)
      (fun _ q=>if_neg (not_lt.mpr q)) hi s]
    exact .resume (ih ci hi) (by rw [List.length_map,l]) s ne

theorem Segment.children (a : Segment h b c t i D)
    (r : Shape u i (i+D.length) (i+D.length) E) (hi : 8≤ i) (n) :
    Segment h b c (many Plan.child t u n) i (D++copies (i+D.length) E n) := by
  induction n with
  | zero => simpa [many,RawTransientClosure.copies] using a
  | succ n ih =>
    rw [many,RawTransientClosure.copies,←List.append_assoc]
    apply Segment.child ih
    rw [List.length_append,copies_len,←Nat.add_assoc]
    exact r.slide (by omega) (by have := a.pos;omega) _

def RowOutcome (t : Plan) (U : Pat) (h b c i : ℕ) (P : Pat) :=
  ∃ u E n, Fall u t ∧ Segment h b c u i E ∧ P=U++copies i E (n+1)

def RowMoves (t : Plan) (U : Pat) (h b c i : ℕ) (D : Pat) :=
  ∃ Q,Branch (U++D) Q ∧ ∀ m,RowOutcome t U h b c i (Q m)

theorem row_one (a : Fall u t) (r : Segment h b c u i D) : RowOutcome t U h b c i (U++D) :=
  ⟨u,D,0,a,r,by rw [copies_one]⟩

theorem Segment.shorterNear (a : Segment h b c t i D) (sz : D.length=k+1) (s : Near k v)
    (r : Short (word (k+4) v) w) :
    ∃ u, Fall u (Plan.localW t w) ∧ Segment h b c u i (narrow k i D v) := by
  by_cases e : v=[]
  · exact ⟨_,.localDone,by simpa [e,narrow,arg] using a⟩
  exact ⟨_,.localStep r,.resume a sz s e⟩

theorem Segment.near_step (a : Segment h b c t i D) (sz : D.length=k+1) (hc : 8≤ i)
    (ad : U.length+1=i) (g : Near k (w++[l]))
    (v : Valid (U++narrow k i D (w++[l]))) (s : Stable (U++narrow k i D (w++[l]))) :
    RowMoves (Plan.localW t (word (k+4) (w++[l]))) U h b c i (narrow k i D (w++[l])) := by
  have z := g _ (List.mem_append_right _ (List.mem_singleton_self _))
  have ew : word (k+4) (w++[l])=word (k+4) w++[l] := by simp [word]
  rw [ew]
  cases l with
  | root => exact False.elim z
  | ptr p =>
    rcases z with rfl|hp
    · refine ⟨fun m=>U++copies i (narrow k i D w) (2^(m+1)),limit_branch ?_,fun m=>?_⟩
      · intro m
        have eq : U++narrow k i D (w++[.ptr 7])=U++narrow k i D w++[pt i (i+(k+1)+w.length)] := by
          simp [narrow,append,arg,letter,addr,List.append_assoc,show i-3+3=i by omega]
        rw [eq] at v ⊢
        erw [(node_run (p:=i) (by omega) v m).2,show i-1=U.length by omega,
          List.take_left,List.drop_left]
      obtain ⟨u,r,y⟩ := a.shorterNear sz g.left (pop_short _ (.ptr 7))
      exact ⟨u,_,count m,r,y,by rw [count_eq]⟩
    refine ⟨_,narrow_internal (k:=k) ad hc sz g hp v s,fun m=>?_⟩
    obtain ⟨u,r,y⟩ := a.shorterNear sz (g.left.rep_ok hp m)
      (by rw [rep_eq (by omega : 3≤k+4) hp];exact repeat_short _ (by omega) _)
    exact row_one r y
  | pair q p =>
    have hp := z.2.2
    refine ⟨_,narrow_pair (k:=k) ad hc sz g hp v s,fun m=>?_⟩
    obtain ⟨u,r,y⟩ := a.shorterNear sz (g.left.put_ok hp z.2.1)
      (by rw [put_eq (by omega : 3≤k+4) hp];exact attach_short _ _ (by omega))
    exact row_one r y

theorem Segment.open_child (a : Segment h b c t i D) (sz : D.length=k+1) (hc : 8≤ i)
    (ad : U.length+1=i) (v : Valid (U++(D++chunk i (i+D.length) [])))
    (s : Stable (U++(D++chunk i (i+D.length) []))) :
    RowMoves (Plan.child t bottom) U h b c i (D++chunk i (i+D.length) []) := by
  rw [←List.append_assoc,sz] at v s
  rw [sz]
  have f : Fit (U++D) i (i+(k+1)) [] :=
    ⟨by omega,by omega,by rw [List.length_append];omega,by simp [Legal],v,s⟩
  refine ⟨_,by rw [←List.append_assoc];exact open_root f,fun m=>?_⟩
  rw [←send_eq k hc]
  exact row_one (.release (script_word_acc (send_ok k m).legal _))
    (.resume a sz (send_ok k m) (by simp [sendNear]))

theorem Segment.advance (a : Segment h b c t i D) (hi : 8≤ i) (ad : U.length+1=i)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    D=[translated h b c i] ∨ RowMoves t U h b c i D := by
  cases a with
  | base => exact .inl rfl
  | @resume t i k D w a sz g ne =>
    rcases RawPairWords.nil_or_snoc w with e|⟨w,l,rfl⟩
    · contradiction
    exact .inr (a.near_step sz hi ad g v s)
  | @child t u i D E a r =>
    right
    have pos := a.pos
    rcases r.advance (U:=U++D) (by omega) (by omega) (by rw [List.length_append];omega)
      (by rw [List.append_assoc];exact v) (by rw [List.append_assoc];exact s)
      with (⟨_,rfl,rfl⟩|⟨bad,_⟩)|⟨Q,f,g⟩
    · exact a.open_child (Nat.sub_add_cancel pos).symm hi ad v s
    · omega
    refine ⟨Q,by rw [←List.append_assoc];exact f,fun m=>?_⟩
    obtain ⟨y,F,n,d,r,e⟩ := g m
    rw [e,List.append_assoc]
    exact row_one (.children _ d) (a.children r hi _)

theorem Segment.extend (a : Segment h b c t i D) (ad : U.length+1=i) (r : History i (U++D) V) :
    ∃ x F,Segment h b c x i F ∧ V=U++F := by
  induction r with
  | nil => exact ⟨_,_,a,rfl⟩
  | @snoc V E u _ z ih =>
    obtain ⟨y,F,k,rfl⟩ := ih
    rw [List.length_append,show U.length+F.length+1=i+F.length by omega] at z
    exact ⟨_,_,.child k z,List.append_assoc ..⟩

inductive Archive (h b c : ℕ) (U : Pat) : Pat → Prop
  | nil : Archive h b c U U
  | snoc {V D : Pat} {t : Plan} :
      Archive h b c U V → Segment h b c t (V.length+1) D → Archive h b c U (V++D)

theorem Archive.pre (a : Archive h b c U V) : U <+: V := by
  induction a with
  | nil => simp
  | snoc _ _ ih => exact ih.trans (List.prefix_append ..)

theorem Archive.trans (a : Archive h b c U V) (r : Archive h b c V W) : Archive h b c U W := by
  induction r with
  | nil => exact a
  | snoc _ g ih => exact .snoc ih g

theorem Archive.rep (a : Segment h b c t i D) (hb : h<b) (bc : b<c) (ci : c< i) (hi : 8≤ i)
    (ad : U.length+1=i) (n) : Archive h b c U (U++copies i D n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using (Archive.nil : Archive h b c U U)
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    apply Archive.snoc ih (t:=t)
    rw [List.length_append,copies_len,show U.length+D.length*n+1=i+D.length*n by omega]
    exact a.shift hb bc ci hi _

def exposed (V : Pat) (h b c : ℕ) := V++[translated h b c (V.length+1)]

def Exposes (U : Pat) (h b c : ℕ) (P V : Pat) :=
  Archive h b c U V ∧ Valid (exposed V h b c) ∧ Stable (exposed V h b c) ∧ Calls (exposed V h b c) P

theorem Segment.finish (a : Segment h b c t i D) (hb : h<b) (bc : b<c) (ci : c< i)
    (hi : 8≤ i) (ad : U.length+1=i) (v : Valid (U++D)) (s : Stable (U++D)) :
    (∃ V,Exposes U h b c (U++D) V) ∧
    (Ranked (U++D) ↔ ∀ V,Exposes U h b c (U++D) V → Ranked (exposed V h b c)) := by
  induction a.acc generalizing U i D with
  | intro t _ ih =>
    have fw : Ranked (U++D) → ∀ V,Exposes U h b c (U++D) V → Ranked (exposed V h b c) :=
      fun r _ z=>RawLiteralReach.Reaches.ranked z.2.2.2 r
    rcases a.advance hi ad v s with rfl|⟨Q,f,g⟩
    · subst i
      have z : Exposes U h b c (exposed U h b c) U := ⟨.nil,v,s,.refl⟩
      exact ⟨⟨_,z⟩,fw,fun all=>all _ z⟩
    have subcase (m) : (∃ V,Exposes U h b c (U++D) V) ∧
        ((∀ V,Exposes U h b c (U++D) V → Ranked (exposed V h b c)) → Ranked (Q m)) := by
      obtain ⟨u,B,n,d,r,eq⟩ := g m
      let Z := U++copies i B n
      let C := B.map (mapRow (sh i (B.length*n)))
      have q : Q m=Z++C := by rw [eq,RawTransientClosure.copies,←List.append_assoc]
      have pre := Archive.rep r hb bc ci hi ad n
      have adr : Z.length+1=i+B.length*n := by unfold Z;rw [List.length_append,copies_len];omega
      obtain ⟨v',s'⟩ := f.post v s m
      rw [q] at v' s' ⊢
      have extend (V) (z : Exposes Z h b c (Z++C) V) : Exposes U h b c (U++D) V := by
        have path := (f.call m).to_reflTransGen
        rw [q] at path
        exact ⟨pre.trans z.1,z.2.1,z.2.2.1,z.2.2.2.trans path⟩
      obtain ⟨⟨V,z⟩,j⟩ := ih u d (r.shift hb bc ci hi (B.length*n))
        (by omega) (by omega) adr v' s'
      exact ⟨⟨V,extend V z⟩,fun all=>j.mpr fun V z=>all V (extend _ z)⟩
    exact ⟨(subcase 0).1,fw,fun all=>f.iff_rank.mpr fun m=>(subcase m).2 all⟩

theorem row_finish (a : Seen ⟨U,h,b,mixed,1⟩)
    (r : History (b+5) (beforeRow U h b++[translated h b (b+4) (b+5)]) V)
    (f : Fit V (b+5) (V.length+1) []) :
    let Q := showAt V (b+5) (V.length+1) []
    (∃ Z,Exposes (beforeRow U h b) h b (b+4) Q Z) ∧
    (Ranked Q ↔ ∀ Z,Exposes (beforeRow U h b) h b (b+4) Q Z → Ranked (exposed Z h b (b+4))) := by
  have g : Frames.Ready U h b mixed 1 := a.ready
  have ad : (beforeRow U h b).length+1=b+5 := by
    have := g.addr;simp [beforeRow,cell,mixed];omega
  have base : Segment h b (b+4) single (b+5) [translated h b (b+4) (b+5)] := .base
  obtain ⟨_,F,z,rfl⟩ := base.extend ad r
  have t := Segment.child z (Shape.old (Has.base (w:=[]) (by simp [Legal])))
  have eq : showAt (beforeRow U h b++F) (b+5) ((beforeRow U h b++F).length+1) []=
      beforeRow U h b++(F++chunk (b+5) (b+5+F.length) []) := by
    rw [showAt,List.append_assoc,List.length_append];congr 3;omega
  have l := g.low
  have k := g.lt
  have u := t.finish k (by omega) (by omega) (by omega) ad (eq ▸ f.v) (eq ▸ f.s)
  rwa [←eq] at u

#print axioms Segment.acc
#print axioms Segment.pos
#print axioms Segment.shift
#print axioms Segment.children
#print axioms row_one
#print axioms Segment.shorterNear
#print axioms Segment.near_step
#print axioms Segment.open_child
#print axioms Segment.advance
#print axioms Segment.extend
#print axioms Archive.pre
#print axioms Archive.trans
#print axioms Archive.rep
#print axioms Segment.finish
#print axioms row_finish
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
