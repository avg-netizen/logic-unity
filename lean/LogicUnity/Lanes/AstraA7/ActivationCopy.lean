import LogicUnity.Lanes.AstraA7.ActivationOrder

/-! Saved intervals support a uniform change of addresses, including
the actual map at activation. -/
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

theorem header_map {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x)
    (up : ∀ x,b≤x → f x=x+d) (h n) :
    (header h b n).map (mapRow f)=header (f h) (b+d) n := by
  have g (k) : (batch h b [.root] k).map (mapRow f)=batch (f h) (b+d) [.root] k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [batch,List.map_append,ih,batch]
      congr 1
      simp [cell,rows,face,row,mapRow,fix,up _ le_rfl,
        up (b+1+2*k) (by omega),up (b+1+2*k+1) (by omega),up (b+1+2*k+1+1) (by omega)]
      omega
  simp [header,g,pt,mapRow,fix,up _ le_rfl,up (b+1) (by omega)]
  omega

theorem map_tail {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,c≤x → f x=x+d)
    (s : Legal w) (h n) :
    (arg h c (c+n) w).map (mapRow f)=arg (f h) (c+d) (c+d+n) w := by
  have r : (arg h c (c+n) w).map (mapRow f)=arg (f h) (c+d) (c+n+d) (w.map (ren id)) := by
    apply map_arg fix (fun _ a=>up _ (by omega)) _ s
    intro x _
    simp only [id,addr]
    split
    · rfl
    rw [up _ (by omega)];omega
  have rid : ren id=id := funext fun l=>RawPairWords.ren_id_of (fun _=>rfl) l
  rwa [rid,List.map_id,Nat.add_right_comm] at r

theorem panel_map {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x)
    (up : ∀ x,c≤x → f x=x+d) (h b r) :
    (panel h b c r).map (mapRow f)=panel (f h) (f b) (c+d) r := by
  have aux (i) (ci : c≤ i) :
      (rows h b c i (roots r)).map (mapRow f)=rows (f h) (f b) (c+d) (i+d) (roots r) := by
    induction r generalizing i with
    | zero => rfl
    | succ r ih =>
      simp only [roots,List.replicate_succ,rows,List.map_cons] at *
      rw [ih _ (by omega),show i+1+d=i+d+1 by omega]
      congr 1
      simp [row,mapRow,up _ le_rfl,up _ ci,up (i+1) (by omega)];omega
  rw [panel,cell,List.map_cons,aux _ (by omega)]
  simp [panel,cell,face,mapRow,fix,up _ le_rfl,up (c+1) (by omega),Nat.add_right_comm]

theorem full_map {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x)
    (up : ∀ x,b≤x → f x=x+d) (h r n) :
    (fullBlock h b r n).map (mapRow f)=fullBlock (f h) (b+d) r n := by
  have g (k) : (batch h b (roots (r+1)) k).map (mapRow f)=
      batch (f h) (b+d) (roots (r+1)) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [batch,List.map_append,ih,batch]
      let c := b+1+((roots (r+1)).length+1)*k
      have z := panel_map (c:=c) (d:=d) fix (fun _ a=>up _ (by unfold c at *;omega)) h b (r+1)
      rw [up _ le_rfl,show c+d=b+d+1+((roots (r+1)).length+1)*k by unfold c;omega] at z
      exact congrArg _ z
  simp [fullBlock,g,pt,mapRow,fix,up _ le_rfl,up (b+1) (by omega)]
  omega

theorem panel_safe (bc : b<c) (r) : Safe h b (panel h b c r) := by
  have aux (i) (ci : c≤ i) : Safe h b (rows h b c i (roots r)) := by
    induction r generalizing i with
    | zero => simp [roots,rows,Safe]
    | succ r ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp [row,suitable,gapHi];omega
      exact ih _ (by omega) _ hx
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · simp [face,suitable];omega
  exact aux _ (by omega) _ hx

theorem full_safe (h b r n) : Safe h b (fullBlock h b r n) := by
  have g (k) : Safe h b (batch h b (roots (r+1)) k) := by
    induction k with
    | zero => simp [Safe,batch]
    | succ k ih =>
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ih _ hx
      exact panel_safe (by omega) (r+1) _ hx
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · simp [pt,suitable]
  exact g _ _ hx

theorem Shape.map (a : Shape t h b c D) {f : ℕ→ℕ}
    (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,c≤x → f x=x+d)
    (lt : b<c → f b<c+d) :
    Shape t (f h) (f b) (c+d) (D.map (mapRow f)) := by
  induction a with
  | old r => rw [up _ le_rfl];exact .old (r.map fix up)
  | roots => rw [up _ le_rfl,header_map fix up];exact .roots
  | full => rw [up _ le_rfl,full_map fix up];exact .full
  | bank bc hc => rw [panel_map fix up];exact .bank (lt bc) (by omega)
  | short _ l hc s n i =>
    rw [narrow_map fix up hc s]
    exact .short (i up lt) (by rw [List.length_map,l]) (by omega) s n
  | @face h b c bc =>
    have eq : ([Frames.face h b c] : Pat).map (mapRow f)=[Frames.face (f h) (f b) (c+d)] := by
      simp [Frames.face,mapRow,fix,up c le_rfl,up (c+1) (by omega),Nat.add_right_comm]
    rw [eq];exact .face (lt bc)
  | @child t u h b c D E a g i j =>
    rw [List.map_append]
    apply Shape.child (i up lt)
    rw [List.length_map,Nat.add_right_comm,←up c le_rfl]
    have e := up (c+D.length) (by omega)
    have k := j (fun _ z=>up _ (by omega)) (by omega)
    rwa [e] at k
  | @save t u h b D E a g i j =>
    rw [List.map_append,←up b le_rfl]
    apply Shape.save (by rw [up _ le_rfl];simpa only [up _ le_rfl] using i up lt)
    rw [List.length_map,up _ le_rfl,Nat.add_right_comm]
    simpa only [up _ le_rfl] using j (fun _ z=>up _ (by omega)) (by rw [up _ le_rfl];omega)
  | @localW t h b c D w a big s ne i =>
    rw [block,List.map_append,map_tail fix up (s.legal big),fix _ le_rfl]
    simpa only [block,List.length_map] using Shape.localW (i up lt)
      (by simpa only [List.length_map] using big)
      (by simpa only [List.length_map] using s) ne
  | @script t h b D w a s ne i =>
    have k := i up lt
    rw [up _ le_rfl] at k
    rw [mix,List.map_append,map_tail fix up s.1,up _ le_rfl]
    simpa only [mix,List.length_map] using Shape.script k
      (by simpa only [List.length_map] using s) ne

theorem Shape.shift (a : Shape t h b c D) (hh : 3<h) (hb : h<b) (d) :
    Shape t h (sh c d b) (c+d) (D.map (mapRow (sh c d))) := by
  have bc := a.size.1
  have g := a.map (f:=sh c d) (d:=d)
    (by intros;unfold sh;split <;> omega) (fun _ q=>if_neg (not_lt.mpr q))
    (by intro q;rw [show sh c d b=b from if_pos q];omega)
  rwa [show sh c d h=h from if_pos (by omega)] at g

theorem Shape.childCopies (a : Shape t h b c D) (r : Shape u c (c+D.length) (c+D.length) E)
    (hc : 3<c) (n) :
    Shape (many Plan.child t u n) h b c (D++copies (c+D.length) E n) := by
  induction n with
  | zero => simpa [many,RawTransientClosure.copies] using a
  | succ n ih =>
    rw [many,RawTransientClosure.copies,←List.append_assoc]
    apply Shape.child ih
    rw [List.length_append,copies_len,←Nat.add_assoc]
    simpa only [sh,lt_self_iff_false,if_false] using r.shift hc (by have := a.pos;omega) (E.length*n)

theorem Shape.saveCopies (a : Shape t h b b D) (r : Shape u h b (b+D.length) E)
    (hh : 3<h) (hb : h<b) (n) :
    Shape (many Plan.save t u n) h b b (D++copies (b+D.length) E n) := by
  induction n with
  | zero => simpa [many,RawTransientClosure.copies] using a
  | succ n ih =>
    rw [many,RawTransientClosure.copies,←List.append_assoc]
    apply Shape.save ih
    rw [List.length_append,copies_len,←Nat.add_assoc]
    have g := r.shift hh hb (E.length*n)
    rwa [show sh (b+D.length) (E.length*n) b=b from if_pos (by have := a.pos;omega)] at g

theorem Shape.safe (a : Shape t h b c D) : Safe h b D := by
  induction a with
  | old r =>
    obtain ⟨n,g⟩ := r.level
    exact (g n le_rfl).safe
  | @roots h b n =>
    have z (k) : Safe h b (batch h b [.root] k) := by
      induction k with
      | zero => simp [batch,Safe]
      | succ k ih =>
        intro r hr
        rcases List.mem_append.mp hr with hr|hr
        · exact ih r hr
        simp [cell,rows] at hr
        rcases hr with rfl|rfl <;> simp [Frames.face,row,suitable,gapHi] <;> omega
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · simp [pt,suitable]
    exact z _ _ hr
  | full => exact full_safe _ _ _ _
  | bank bc => exact panel_safe bc _
  | short a _ hc s _ i => exact narrow_safe a.size.1 hc s i
  | face bc =>
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    simp [Frames.face,suitable];omega
  | child a _ i j =>
    have bc := a.size.1
    intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact i _ hr
    obtain ⟨g,k⟩ := j _ hr
    exact ⟨fun x hx=>by have := g _ hx;omega,fun z=>by have := k z;omega⟩
  | save _ _ i j =>
    intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact i _ hr
    exact j _ hr
  | localW a big s _ i =>
    have bc := a.size.1
    intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact i _ hr
    obtain ⟨g,k⟩ := safe_arg (h:=3) (.inl le_rfl) (by omega) (s.legal big) r hr
    exact ⟨fun x hx=>by have := g _ hx;omega,fun z=>by have := k z;omega⟩
  | script _ s _ i =>
    intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact i _ hr
    exact safe_arg (.inr rfl) (by omega) s.1 r hr

theorem Shape.activate (a : Shape t h b b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++D++[Frames.face h b (b+D.length)]))
    (s : Stable (U++D++[Frames.face h b (b+D.length)])) :
    ∃ E,Shape (Plan.child t t) h b b (D++E) ∧
      Branch (U++D++[Frames.face h b (b+D.length)]) (fun _=>U++D++E) := by
  have := a.wide
  let f := att h b D.length
  have fix (x) (a : x≤3) : f x=x := if_pos (by omega)
  have up (x) (a : b≤x) : f x=x+D.length := by unfold f att;split_ifs <;> omega
  have z := a.map fix up (by omega)
  rw [show f h=b by simp [f,att,hb],up _ le_rfl] at z
  refine ⟨_,.child a z,?_⟩
  apply face_branch (S:=D) rfl ad hh hb (by omega) (by simp;omega) v s
  · exact fun r hr=>(a.safe _ hr).2
  · exact fun _=>rfl
  intro no
  exact (no (fun r hr x hx=>by have := (a.safe _ hr).1 _ hx;omega)).elim

theorem panel_succ (h b c r) : panel h b c (r+1)=
    panel h b c r++[row h b c (c+1+r) .root] := by
  simp [panel,cell,Frames.append,rows,roots,List.replicate_add]

theorem root_copy {j : ℕ} {Z : Pat} (a : Safe h b D) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (cut : b+D.length=c) (pre : U++D <+: Z)
    (v : Valid (Z++[row h b c j .root])) (s : Stable (Z++[row h b c j .root])) :
    Branch (Z++[row h b c j .root]) (fun _=>Z++D.map (mapRow (action h b j c))) := by
  let r := row h b c j .root
  let f := action h b j c
  obtain ⟨T,rfl⟩ := pre
  let Z := U++D++T
  change Valid (Z++[r]) at v
  change Stable (Z++[r]) at s
  change Branch (Z++[r]) (fun _=>Z++D.map (mapRow f))
  have st := stable_prefix v s (List.prefix_append ..)
  have head : 3≤hd r := hh.le
  have span : spanRows Z r=D := by
    rw [spanRows,show cutLo r=b by rfl,show cutHi r=c by rfl]
    unfold Z
    rw [show b-1=U.length by omega,List.append_assoc,List.drop_left,
      show c-b=D.length by omega,List.take_left]
  have sub : U++D<+:Z++[r] := (List.prefix_append ..).trans (List.prefix_append ..)
  have pre : base<+:U++D := List.prefix_of_prefix_length_le v.starts sub
    (by change 2≤_;rw [List.length_append];omega)
  have bounds := valid_suffix_bounds (v.prefix pre sub) (U:=U) (B:=D) rfl ad
  have ok (e) (he : e∈D) (x) (hx : x∈e.1) : apEntry r.1 r.2 x=some (f x) := by
    have bound : x≤c := by have := bounds _ he _ hx;omega
    have dom := (a _ he).1 _ hx
    rcases lt_trichotomy x h with lo|rfl|hi
    · simp [r,row,apEntry,fromEnd,f,action,lo,show ¬c<x by omega]
    · simp [r,row,apEntry,fromEnd,f,action,hb,show ¬c<x by omega]
    · simp [r,row,apEntry,fromEnd,f,action,not_lt.mpr hi.le,show ¬c<x by omega,show ¬x<b by omega]
      omega
  have fit : Fits r (spanRows Z r) := by
    rw [span]
    exact fun e he x hx=>⟨_,ok _ he _ hx⟩
  have cp := copied_of_fits v head fit
  have m := Five.scheduled v st cp (by
    intro e he su mv
    rw [span] at he
    have z := (a _ he).2 su
    have lo : gapHi e<b := mv.2
    omega)
  have em : (spanRows Z r).map (mapRow (act r))=D.map (mapRow f) := by
    rw [span]
    apply List.map_congr_left
    intro e he
    exact Prod.ext (List.map_congr_left (fun x hx=>act_eq (rowAt_last v) (ok _ he _ hx))) rfl
  rw [em] at m
  have ca := high_case v head fit
  refine ⟨fun _=>.single ⟨0,by erw [rawStep,ca];exact m⟩,?_⟩
  simp only [forall_const]
  exact exists_congr fun _=>AstraA6.moves_rank_iff (k:=1)
    (by erw [moves,if_pos ca,m];rfl)

/-- A translated root reads the entire parent before the current face,
including all previously saved children. -/
theorem Shape.lower (a : Shape t h b b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (hc : 8≤b+D.length)
    (v : Valid (U++(D++panel h b (b+D.length) (n+1))))
    (s : Stable (U++(D++panel h b (b+D.length) (n+1)))) :
    ∃ E, Shape (Plan.save t (Plan.child (anchor n) t)) h b b E ∧
      Branch (U++(D++panel h b (b+D.length) (n+1))) (fun _=>U++E) := by
  let c := b+D.length
  let j := c+1+n
  let Z := U++D++panel h b c n
  let r := row h b c j .root
  let f := action h b j c
  have wide := a.wide
  have bc : b<c := by unfold c;omega
  have cj : c<j := by unfold j;omega
  have eq : U++(D++panel h b c (n+1))=Z++[r] := by
    simp only [Z,r,j,panel_succ,List.append_assoc]
  rw [eq] at v s ⊢
  have up (x) (bx : b≤x) : f x=x+(j-b) := by unfold f action;split_ifs <;> omega
  have z := a.map (d:=j-b) (f:=f) (by intros;unfold f action;split_ifs <;> omega) up (by omega)
  rw [show f h=c by simp [f,action,hb],up _ le_rfl,show b+(j-b)=j by omega] at z
  have z' : Shape t c (c+(panel h b c n).length) (c+(panel h b c n).length) (D.map (mapRow f)) := by
    rw [panel_length,show c+(n+1)=j by unfold j;omega];exact z
  refine ⟨D++(panel h b c n++D.map (mapRow f)),.save a (.child (of_panel h n bc hc) z'),?_⟩
  have res : U++(D++(panel h b c n++D.map (mapRow f)))=Z++D.map (mapRow f) := by
    simp [Z]
  rw [res]
  exact root_copy a.safe hh hb ad rfl (List.prefix_append ..) v s

#print axioms header_map
#print axioms map_tail
#print axioms panel_map
#print axioms full_map
#print axioms panel_safe
#print axioms full_safe
#print axioms Shape.map
#print axioms Shape.shift
#print axioms Shape.childCopies
#print axioms Shape.saveCopies
#print axioms Shape.safe
#print axioms Shape.activate
#print axioms panel_succ
#print axioms root_copy
#print axioms Shape.lower
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
