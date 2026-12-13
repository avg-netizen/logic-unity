import LogicUnity.Lanes.AstraA7.ActivationCopy

/-! Literal steps for the order of saved transformations. Even the
one-row opening is a strict step when viewed from the earlier cut. -/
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

def Outcome (t : Plan) (U : Pat) (h b c : ℕ) (P : Pat) :=
  ∃ u E n, Fall u t ∧ Shape u h b c E ∧ P=U++copies c E (n+1)

def Moves (t : Plan) (U : Pat) (h b c : ℕ) (D : Pat) :=
  ∃ Q, Branch (U++D) Q ∧ ∀ m, Outcome t U h b c (Q m)

theorem one (a : Fall u t) (r : Shape u h b c D) : Outcome t U h b c (U++D) :=
  ⟨u,D,0,a,r,by rw [copies_one]⟩

theorem Shape.smaller (a : Shape t h b c D) (big : 3≤D.length) (s : Local D.length v)
    (r : Short (word D.length v) w) :
    ∃ u, Fall u (Plan.localW t w) ∧ Shape u h b c (block c D v) := by
  by_cases e : v=[]
  · exact ⟨_,.localDone,by simpa [e,block,Saved.arg] using a⟩
  exact ⟨_,.localStep r,.localW a big s e⟩

theorem Shape.local_step (a : Shape t h b c D) (f : Tower.Ready U c D (w++[l])) :
    Moves (Plan.localW t (word D.length (w++[l]))) U h b c (block c D (w++[l])) := by
  have z := f.letters _ (List.mem_append_right _ (List.mem_singleton_self _))
  have s := f.letters.left
  have big := f.wide
  have ew : word D.length (w++[l])=word D.length w++[l] := by simp [word]
  rw [ew]
  cases l with
  | root => exact False.elim z
  | ptr p =>
    rcases z with rfl|hp
    · refine ⟨fun m=>U++RawTransientClosure.copies c (block c D w) (2^(m+1)),limit_branch ?_,fun m=>?_⟩
      · intro m
        have v := f.v
        rw [Tower.snoc] at v
        change rawStep (render U c D (w++[.ptr 4])) m=_
        rw [Tower.snoc]
        erw [(node_run (p:=c) f.pos.le v m).2,render,
          show c-1=U.length by have := f.atU;omega,List.take_left,List.drop_left]
      obtain ⟨u,r,s⟩ := a.smaller big s (pop_short _ (.ptr 4))
      exact ⟨u,_,count m,r,s,by rw [count_eq]⟩
    refine ⟨_,internal f hp,fun m=>?_⟩
    obtain ⟨u,r,s⟩ := a.smaller big (s.rep_ok hp m)
      (by rw [rep_eq big hp];exact repeat_short _ (by omega) _)
    exact one r s
  | pair q p =>
    have hp := z.2.2
    refine ⟨_,pair f hp,fun m=>?_⟩
    obtain ⟨u,r,s⟩ := a.smaller big (s.put_ok hp z.2.1)
      (by rw [put_eq big hp];exact attach_short _ _ (by omega))
    exact one r s

theorem Shape.return_step (a : Shape t h b c D) (big : 3≤D.length)
    (hc : 3<c) (ad : U.length+1=c)
    (v : Valid (U++(D++chunk c (c+D.length) [])))
    (s : Stable (U++(D++chunk c (c+D.length) []))) :
    Moves (Plan.child t bottom) U h b c (D++chunk c (c+D.length) []) := by
  rw [←List.append_assoc] at v s
  have f : Fit (U++D) c (c+D.length) [] :=
    ⟨hc,by omega,by rw [List.length_append];omega,by simp [Legal],v,s⟩
  refine ⟨_,by rw [←List.append_assoc];exact open_root f,fun m=>?_⟩
  rw [←give_eq]
  have g := give_ok D big m
  exact one (.release (local_acc g big)) (.localW a big g (by simp [give]))

theorem Shape.shorterKeys (a : Shape t h b b D) (s : keysAt D.length v)
    (r : Short (word D.length v) w) :
    ∃ u, Fall u (Plan.script t w) ∧
      Fall (Plan.child u u) (Plan.script t w) ∧ Shape u h b b (mix h b D v) := by
  by_cases e : v=[]
  · exact ⟨_,.scriptDone,.lastKey,by simpa [e,mix,arg] using a⟩
  exact ⟨_,.scriptStep r,.fire r,.script a s e⟩

theorem Shape.keys_step (a : Shape t h b b D) (f : FitKeys U h b D (w++[l])) (z0 : keysAt D.length (w++[l])) :
    Moves (Plan.script t (word D.length (w++[l]))) U h b b (mix h b D (w++[l])) := by
  have z := z0.2 _ (List.mem_append_right _ (List.mem_singleton_self _))
  have ok : legal l := f.letters _ (List.mem_append_right _ (List.mem_singleton_self _))
  have s := z0.left
  have big := f.wide
  have ew : word D.length (w++[l])=word D.length w++[l] := by simp [word]
  rw [ew]
  rcases z with rfl|g
  · obtain ⟨_,_,less,r⟩ := a.shorterKeys s (pop_short _ key)
    have v := f.v
    have u := f.s
    rw [snoc,draw,Nat.add_assoc b D.length,←mix_length h b D w] at v u
    obtain ⟨E,e,br⟩ := r.activate f.pos f.lt f.atU v u
    refine ⟨fun _=>U++mix h b D w++E,?_,fun _=>?_⟩
    · change Branch (draw U h b D (w++[key])) _
      rw [snoc,draw, Nat.add_assoc b D.length,←mix_length h b D w]
      exact br
    rw [List.append_assoc]
    exact one less e
  cases l with
  | root => exact False.elim ok
  | ptr p =>
    have hp := g p (by simp [names])
    refine ⟨_,internalKeys f hp,fun m=>?_⟩
    obtain ⟨_,r,_,u⟩ := a.shorterKeys (s.repeat big hp m)
      (by rw [rep_eq big hp];exact repeat_short _ (by omega) _)
    exact one r u
  | pair q p =>
    have hq := g q (by simp [names])
    have qp := ok.2.1
    have hp : D.length+4≤p := by omega
    refine ⟨_,pairKeys f hp,fun _=>?_⟩
    obtain ⟨_,r,_,u⟩ := a.shorterKeys (s.put big hq qp)
      (by rw [put_eq big hp];exact attach_short _ _ (by omega))
    exact one r u

def opened (d m : ℕ) : Word :=
  key :: .ptr (d+4) :: List.replicate (count m+1) (.pair (d+4) (d+4+1))

theorem opened_ok (hd : 3≤d) (m) : keysAt d (opened d m) := by
  constructor
  · intro l r
    rcases List.mem_cons.mp r with rfl|r
    · simp [key,legal,slot]
    rcases List.mem_cons.mp r with rfl|r
    · exact .inr (by omega)
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp r
    exact ⟨.inr (.inr (by omega)),by omega,.inr (by omega)⟩
  intro l r
  rcases List.mem_cons.mp r with rfl|r
  · exact .inl rfl
  rcases List.mem_cons.mp r with rfl|r
  · right;simp [names]
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp r
  right;simp [names]

theorem opened_eq (U : Pat) (h b : ℕ) (D : Pat) (m : ℕ) :
    draw U h b D (opened D.length m)=
      run (U++D++[face h b (b+D.length)]) (b+D.length) (b+D.length+1) [] (count m) := by
  have e := batch_arg h b (D.length+4) (D.length+4+1) (count m+1)
  have x : addr h b (D.length+4)=b+D.length := by unfold addr;split <;> omega
  have y : addr h b (D.length+4+1)=b+D.length+1 := by unfold addr;split <;> omega
  rw [x,y] at e
  simp only [draw,mix,opened,arg,letter,key,x,e,run,List.append_assoc,List.singleton_append]
  rfl

theorem Shape.open_one (a : Shape t h b b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++(D++([Frames.face h b (b+D.length)]++chunk (b+D.length) (b+D.length+1) []))))
    (s : Stable (U++(D++([Frames.face h b (b+D.length)]++chunk (b+D.length) (b+D.length+1) [])))) :
    Moves (Plan.save t (Plan.child single bottom)) U h b b
      (D++([Frames.face h b (b+D.length)]++chunk (b+D.length) (b+D.length+1) [])) := by
  simp only [←List.append_assoc] at v s
  have f : Fit (U++D++[Frames.face h b (b+D.length)]) (b+D.length) (b+D.length+1) [] :=
    ⟨by omega,by omega,by simp;omega,by simp [Legal],v,s⟩
  refine ⟨_,by simp only [←List.append_assoc];exact open_root f,fun m=>?_⟩
  rw [←opened_eq]
  have r := opened_ok a.wide m
  exact one (.openOne (script_word_acc r.1 _)) (.script a r (by simp [opened]))

theorem jump_step (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++header h b (n+1))) (s : Stable (U++header h b (n+1))) :
    Moves (batchR n) U h b b (header h b (n+1)) := by
  have eq (U h b n) : run U h b [.root] n=U++header h b n := by simp [run,header]
  have f : Frames.Ready U h b ([]++[.root]) (n+1) :=
    ⟨ad,hh,hb,by simp [Plain],by rw [List.nil_append,eq];exact v,
      by rw [List.nil_append,eq];exact s⟩
  have r := of_header h b n
  let c := b+(header h b n).length
  have lt : b<c := by unfold c;have := r.wide;omega
  have g := Shape.save r (Shape.child (.face lt) (of_header c (c+1) n))
  have path := jump_branch f
  rw [List.nil_append,eq] at path
  refine ⟨_,path,fun m=>?_⟩
  have x : source b [.root] (n+1)=c := by simp [source,c,header];omega
  simpa only [Frames.tape,jumpTo,nextA,nextB,nextU,before,List.nil_append,
    x,name,rows,List.append_nil,List.length_nil,Nat.add_zero,eq,c,header,
    List.append_assoc,List.singleton_append,List.length_singleton] using one (U:=U) (.jump n) g

theorem Shape.shorterNear (a : Shape t h b c D) (sz : D.length=2) (hc : 8≤c) (s : Near 1 v)
    (r : Short (word 5 v) w) :
    ∃ u, Fall u (Plan.localW t w) ∧ Shape u h b c (narrow 1 c D v) := by
  by_cases e : v=[]
  · exact ⟨_,.localDone,by simpa [e,narrow,arg] using a⟩
  exact ⟨_,.localStep r,.short a sz hc s e⟩

theorem Shape.near_step (a : Shape t h b c D) (sz : D.length=2) (hc : 8≤c)
    (ad : U.length+1=c) (g : Near 1 (w++[l]))
    (v : Valid (U++narrow 1 c D (w++[l]))) (s : Stable (U++narrow 1 c D (w++[l]))) :
    Moves (Plan.localW t (word 5 (w++[l]))) U h b c (narrow 1 c D (w++[l])) := by
  have z := g _ (List.mem_append_right _ (List.mem_singleton_self _))
  have ew : word 5 (w++[l])=word 5 w++[l] := by simp [word]
  rw [ew]
  cases l with
  | root => exact False.elim z
  | ptr p =>
    rcases z with rfl|hp
    · refine ⟨fun m=>U++copies c (narrow 1 c D w) (2^(m+1)),limit_branch ?_,fun m=>?_⟩
      · intro m
        have eq : U++narrow 1 c D (w++[.ptr 7])=U++narrow 1 c D w++[pt c (c+2+w.length)] := by
          simp [narrow,append,arg,letter,addr,List.append_assoc,show c-3+3=c by omega]
        rw [eq] at v ⊢
        erw [(node_run (p:=c) (by omega) v m).2,show c-1=U.length by omega,
          List.take_left,List.drop_left]
      obtain ⟨u,r,y⟩ := a.shorterNear sz hc g.left (pop_short _ (.ptr 7))
      exact ⟨u,_,count m,r,y,by rw [count_eq]⟩
    refine ⟨_,narrow_internal (k:=1) ad hc sz g hp v s,fun m=>?_⟩
    obtain ⟨u,r,y⟩ := a.shorterNear sz hc (g.left.rep_ok hp m)
      (by rw [rep_eq (by decide : 3≤5) hp];exact repeat_short _ (by omega) _)
    exact one r y
  | pair q p =>
    have hp := z.2.2
    refine ⟨_,narrow_pair (k:=1) ad hc sz g hp v s,fun m=>?_⟩
    obtain ⟨u,r,y⟩ := a.shorterNear sz hc (g.left.put_ok hp z.2.1)
      (by rw [put_eq (by decide : 3≤5) hp];exact attach_short _ _ (by omega))
    exact one r y

theorem Shape.open_two (a : Shape t h b c D) (sz : D.length=2) (hc : 8≤c)
    (ad : U.length+1=c) (v : Valid (U++(D++chunk c (c+D.length) [])))
    (s : Stable (U++(D++chunk c (c+D.length) []))) :
    Moves (Plan.child t bottom) U h b c (D++chunk c (c+D.length) []) := by
  rw [←List.append_assoc,sz] at v s
  rw [sz]
  have f : Fit (U++D) c (c+2) [] :=
    ⟨by omega,by omega,by rw [List.length_append];omega,by simp [Legal],v,s⟩
  refine ⟨_,by rw [←List.append_assoc];exact open_root f,fun m=>?_⟩
  rw [←send_eq 1 hc]
  exact one (.release (script_word_acc (send_ok 1 m).legal _))
    (.short a sz hc (send_ok 1 m) (by simp [sendNear]))

theorem full_eq (U h b r n) :
    run U h b (roots (r+1)) n=U++fullBlock h b r n := by simp [run,fullBlock]

theorem root_pop (f : Frames.Ready U h b (w++[.root]) 0) :
    Branch (run U h b (w++[.root]) 0) (fun m=>run U h b w (count m)) := by
  have z := land f
  have r : Branch (tip U h b w .root) (fun m=>run U h b w (count m)) :=
    limit_branch (fun m=>(pop f m).1)
  refine ⟨fun m=>(r.call m).tail ⟨0,?_⟩,Iff.trans ?_ r.iff_rank⟩
  · simp only [rawStep,z.1];exact z.2
  exact exists_congr fun _=>AstraA6.moves_rank_iff (k:=1)
    (by rw [moves,if_pos z.1,z.2];rfl)

theorem full_step {r : ℕ} (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++fullBlock h b (r+1) n)) (s : Stable (U++fullBlock h b (r+1) n)) :
    Moves (full r n) U h b b (fullBlock h b (r+1) n) := by
  have eq := (congrArg (fun w=>run U h b w n) (roots_succ (r+1))).symm.trans
    (full_eq U h b (r+1) n)
  have f : Frames.Ready U h b (roots (r+1)++[.root]) n :=
    ⟨ad,hh,hb,by rw [←roots_succ];intro l a;exact .inl (List.mem_replicate.mp a).2,
      eq.symm ▸ v,eq.symm ▸ s⟩
  cases n with
  | zero =>
    have z := root_pop f
    rw [eq] at z
    refine ⟨_,z,fun m=>?_⟩
    rw [full_eq]
    exact one (.popFull _ _) (of_group ..)
  | succ n =>
    let B := fullBlock h b (r+1) n
    let c := b+B.length
    have a : Shape (full r n) h b b B := .full
    have wide := a.wide
    have x : source b (roots (r+1)++[.root]) (n+1)=c := by
      rw [←roots_succ];simp [source,c,B,fullBlock];omega
    have l : (roots (r+1)).length=r+1 := List.length_replicate ..
    have u : nextU U h b (roots (r+1)) .root n=U++B++panel h b c (r+1) := by
      rw [nextU,before,x,←roots_succ]
      simp [B,fullBlock,panel,cell,List.append_assoc]
    have y : nextA b (roots (r+1)) .root n=c := by rw [nextA,x];rfl
    have j : nextB b (roots (r+1)) .root n=c+(panel h b c (r+1)).length := by
      rw [nextB,x,l,panel_length];omega
    have z := jump_branch f
    rw [eq] at z
    refine ⟨_,z,fun m=>?_⟩
    simp only [Frames.tape,jumpTo,u,y,j,←roots_succ,full_eq,List.append_assoc]
    exact one (.jumpFull _ _) (.save a (.child
      (.bank (by unfold c at *;omega) (by unfold c at *;omega)) .full))

def Stop (t : Plan) (h b c : ℕ) (D : Pat) :=
  (b=c ∧ t=bottom ∧ D=chunk h b []) ∨
  (b<c ∧ ((t=single ∧ D=[face h b c]) ∨
    (t=Plan.child single bottom ∧ D=[face h b c]++chunk c (c+1) []) ∨
    (∃ r,t=bank r ∧ D=panel h b c (r+1) ∧ 8≤c)))

theorem Shape.advance (a : Shape t h b c D) (hh : 3<h) (hb : h<b) (ad : U.length+1=c)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    Stop t h b c D ∨ Moves t U h b c D := by
  induction a generalizing U with
  | old r =>
    rcases Nest.advance r hh hb ad v s with ⟨rfl,rfl⟩|⟨Q,f,g⟩
    · exact .inl (.inl ⟨rfl,rfl,rfl⟩)
    refine .inr ⟨Q,f,fun m=>?_⟩
    obtain ⟨y,F,n,d,r,e⟩ := g m
    exact ⟨_,_,_,.tree d,.old r,e⟩
  | full => exact .inr (full_step hh hb ad v s)
  | bank bc hc => exact .inl (.inr ⟨bc,.inr (.inr ⟨_,rfl,rfl,hc⟩)⟩)
  | @short t h b c D w a sz hc g ne _ =>
    rcases RawPairWords.nil_or_snoc w with e|⟨w,l,rfl⟩
    · contradiction
    exact .inr (a.near_step sz hc ad g v s)
  | roots => exact .inr (jump_step hh hb ad v s)
  | face bc => exact .inl (.inr ⟨bc,.inl ⟨rfl,rfl⟩⟩)
  | @localW t h b c D w a big g ne _ =>
    have := a.size.1
    rcases RawPairWords.nil_or_snoc w with e|⟨w,l,rfl⟩
    · contradiction
    exact .inr (a.local_step ⟨by omega,big,ad,g,v,s⟩)
  | @script t h b D w a g ne _ =>
    rcases RawPairWords.nil_or_snoc w with e|⟨w,l,rfl⟩
    · contradiction
    exact .inr (a.keys_step ⟨hh,hb,a.wide,ad,g.1,v,s⟩ g)
  | @child t u h b c D E a r _ j =>
    have pos := a.pos
    have bc := a.size.1
    rcases j (U:=U++D) (by omega) (by omega) (by rw [List.length_append];omega)
      (by rw [List.append_assoc];exact v) (by rw [List.append_assoc];exact s)
      with (⟨_,rfl,rfl⟩|⟨bad,_⟩)|⟨Q,f,g⟩
    · rcases a.size.2 with big|⟨lt,⟨rfl,rfl⟩|⟨sz,hc⟩⟩
      · exact .inr (a.return_step big (by omega) ad v s)
      · exact .inl (.inr ⟨lt,.inr (.inl ⟨rfl,rfl⟩)⟩)
      exact .inr (a.open_two sz hc ad v s)
    · omega
    refine .inr ⟨Q,by rw [←List.append_assoc];exact f,fun m=>?_⟩
    obtain ⟨y,F,n,d,r,e⟩ := g m
    rw [e,List.append_assoc]
    exact one (.children _ d) (a.childCopies r (by omega) _)
  | @save t u h b D E a r _ j =>
    have pos := a.pos
    right
    rcases j (U:=U++D) hh hb (by rw [List.length_append];omega)
      (by rw [List.append_assoc];exact v) (by rw [List.append_assoc];exact s)
      with (⟨bad,_⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨k,rfl,rfl,hc⟩⟩)|⟨Q,f,g⟩
    · omega
    · rw [←List.append_assoc] at v s
      obtain ⟨E,e,br⟩ := a.activate hh hb ad v s
      refine ⟨_,by rw [←List.append_assoc];exact br,fun _=>?_⟩
      rw [List.append_assoc]
      exact one .activate e
    · exact a.open_one hh hb ad v s
    · obtain ⟨B,l,br⟩ := a.lower hh hb ad hc v s
      exact ⟨_,br,fun _=>one (.lower _) l⟩
    refine ⟨Q,by rw [←List.append_assoc];exact f,fun m=>?_⟩
    obtain ⟨y,F,n,d,r,e⟩ := g m
    rw [e,List.append_assoc]
    exact one (.stems _ d) (a.saveCopies r hh hb _)

#print axioms one
#print axioms Shape.smaller
#print axioms Shape.local_step
#print axioms Shape.return_step
#print axioms Shape.shorterKeys
#print axioms Shape.keys_step
#print axioms opened_ok
#print axioms opened_eq
#print axioms Shape.open_one
#print axioms jump_step
#print axioms Shape.shorterNear
#print axioms Shape.near_step
#print axioms Shape.open_two
#print axioms full_eq
#print axioms root_pop
#print axioms full_step
#print axioms Shape.advance
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
