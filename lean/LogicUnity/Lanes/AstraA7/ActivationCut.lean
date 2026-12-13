import LogicUnity.Lanes.AstraA7.TwinCut

/-! Pull the complete reparse through all preceding jumps on words of
roots. The first such word comes from [root, ptr 3]. -/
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

abbrev mixed : Word := [.root,.ptr 3]

def Mixed (U : Pat) (h b : ℕ) := Seen ⟨U,h,b,mixed,0⟩

def Pure (w : Word) := ∀ l∈w,l=L.root

theorem Pure.eq (a : Pure w) : w=roots w.length := by
  induction w with
  | nil => rfl
  | cons l v ih =>
    have r := a l (by simp)
    have e := ih (fun _ u=>a _ (List.mem_cons_of_mem _ u))
    rw [List.length_cons,roots,List.replicate_succ,r]
    exact congrArg _ e

theorem turn_pre (w p m) : w <+: turn w p m := by
  obtain ⟨T,t⟩ := RawPairWords.blocks_head p (w.drop (p-3)) (count m)
  exact ⟨T,by simp only [turn,←count_eq,t,←List.append_assoc,List.take_append_drop]⟩

theorem equal_length (p : w <+: v) (e : w.length=v.length) : w=v := by
  obtain ⟨z,rfl⟩ := p
  simp at e; simp [e]

theorem head_or_pure {X : Frames.State} (e : Seen X) :
    Pure X.w ∨ mixed <+: X.w := by
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inr ⟨[.ptr 4],rfl⟩
  | head d prev ih =>
    cases d with
    | jump => exact ih
    | close => exact .inl (by simp [Pure,closeTo])
    | @pop U h b w m =>
      change Pure (w++[.root]) ∨ mixed <+: w++[.root] at ih
      rcases ih with g|g
      · exact .inl fun _ t=>g _ (List.mem_append_left _ t)
      right
      apply List.prefix_of_prefix_length_le g (List.prefix_append ..)
      have le := g.length_le
      simp [mixed] at le ⊢
      by_contra bad
      have eq := equal_length g (by simp [mixed];omega)
      have := congrArg List.getLast? eq
      simp [mixed] at this
    | @point U h b w p m =>
      change Pure (w++[.ptr p]) ∨ mixed <+: w++[.ptr p] at ih
      rcases ih with g|g
      · exact False.elim (by have := g _ (List.mem_append_right _ (List.mem_singleton_self _));contradiction)
      by_cases big : mixed.length≤w.length
      · exact .inr ((List.prefix_of_prefix_length_le g (List.prefix_append ..) big).trans
          (turn_pre ..))
      have le := g.length_le
      have eq := equal_length g (by rw [List.length_append,List.length_singleton] at le ⊢;omega)
      have ep : p=3 := by
        have := congrArg List.getLast? eq
        simpa [mixed,eq_comm] using this
      subst p
      have ew : w=[.root] := List.append_cancel_right eq.symm
      subst w
      left
      suffices ∀ k, Pure (blocks 3 [.root] k) from this _
      intro k
      induction k with
      | zero => simp [Pure,blocks]
      | succ k j =>
        intro l t
        rcases List.mem_append.mp t with t|t
        · exact j _ t
        simpa [ren] using t

theorem before_pure (e : Seen ⟨U,h,b,w++[.ptr p],0⟩) (g : Pure (turn w p m)) :
    Mixed U h b := by
  rcases head_or_pure e with a|a
  · have z := a (.ptr p) (by simp)
    contradiction
  change mixed <+: w++[.ptr p] at a
  have small : w.length<mixed.length := by
    by_contra! big
    have r := (List.prefix_of_prefix_length_le a (List.prefix_append ..) big).trans (turn_pre w p m)
    have := g (.ptr 3) (r.subset (by simp [mixed]))
    contradiction
  have le := a.length_le
  have eq := equal_length a (by rw [List.length_append,List.length_singleton] at le ⊢;omega)
  rw [←eq] at e
  exact e

theorem pure_jump {r k : ℕ} (hh : 3<h) (hb : h<b)
    (a : Shape t (nextA b (roots r) .root k) (nextB b (roots r) .root k)
      (nextB b (roots r) .root k) D) :
    ∃ x F, Shape x h b b F ∧ nextU U h b (roots r) .root k++D=U++F := by
  let B := fullBlock h b r k
  let c := b+B.length
  have z : Shape (group r k) h b b B := of_group h b r k
  have wide := z.wide
  have e : source b (roots r++[.root]) (k+1)=c := by
    rw [←roots_succ];simp [source,c,B,fullBlock];omega
  have u : nextU U h b (roots r) .root k=U++B++panel h b c r := by
    rw [nextU,before,e,←roots_succ]
    simp [B,fullBlock,panel,cell,List.append_assoc]
  have y : nextA b (roots r) .root k=c := by rw [nextA,e];rfl
  have j : nextB b (roots r) .root k=c+(panel h b c r).length := by
    rw [nextB,e,panel_length,roots,List.length_replicate];omega
  rw [y,j] at a
  have g := of_panel h r (b:=b) (c:=c) (by unfold c;omega) (by unfold c;omega)
  exact ⟨_,_,.save z (.child g a),by rw [u];simp only [List.append_assoc]⟩

def AtMixed (P : Pat) (V : Pat) (g j : ℕ) :=
  Mixed V g j ∧ ∃ x F, Shape x g j j F ∧ P=V++F

theorem rebase {X : Frames.State} (e : Seen X) (g : Pure X.w) (ne : X.w≠[])
    (a : Shape t X.a X.b X.b D) :
    ∃ V i j, AtMixed (X.U++D) V i j ∧ i≤X.a ∧ j≤X.b := by
  induction e using Relation.ReflTransGen.head_induction_on generalizing t D with
  | refl => have z := g (.ptr 3) (by simp [start]);contradiction
  | head d prev ih =>
    cases d with
    | close => exact False.elim (ne rfl)
    | pop =>
      apply ih _ (by simp) a
      intro l t
      rcases List.mem_append.mp t with t|t
      · exact g l t
      exact List.mem_singleton.mp t
    | point m =>
      exact ⟨_,_,_,⟨before_pure prev g,_,_,a,rfl⟩,le_rfl,le_rfl⟩
    | @jump U h b w l k =>
      have ew : Pure w := fun _ q=>g _ (List.mem_append_left _ q)
      have el := g l (List.mem_append_right _ (List.mem_singleton_self _))
      subst l
      have f : Frames.Ready U h b (w++[.root]) (k+1) := Seen.ready prev
      have hh := f.low
      have hb := f.lt
      obtain ⟨x,B,z,u⟩ := pure_jump (U:=U) (r:=w.length) (k:=k) hh hb
        (D:=D) (t:=t) (by rw [←ew.eq];exact a)
      rw [←ew.eq] at u
      obtain ⟨V,i,j,r,lo,hi⟩ := ih g ne z
      rw [←u] at r
      dsimp only at lo hi
      exact ⟨V,i,j,r,by simp [jumpTo,nextA,name,source];omega,by simp [jumpTo,nextB,source];omega⟩

theorem Terminal.earlier (a : Terminal U h b V W E) :
    ∃ Z i j, AtMixed (W++E) Z i j ∧ i≤h ∧ j≤b := by
  obtain ⟨_,_,_,rfl,z⟩ := a.reparse
  rw [List.append_assoc]
  exact rebase a.1.1 (by simp [Pure]) (by simp) z

theorem point_not_mixed (f : Frames.Ready U h b (w++[.ptr p]) 0) (m) :
    turn w p m≠mixed := by
  intro e
  obtain ⟨rfl,rfl,l,rfl⟩ := turn_length_two f (m:=m) (by rw [e];rfl)
  cases l <;> simp [turn,blocks,ren,mixed] at e

def beforeRow (U : Pat) (h b : ℕ) :=
  U++[pt h b]++cell h b (b+1) mixed++[face h b (b+4)]

def translated (h b c i : ℕ) := row h b c i .root

theorem Mixed.origin (a : Mixed V i d) :
    ∃ U h b, Seen ⟨U,h,b,mixed,1⟩ ∧ i=b+5 ∧ d=i+1 ∧
      V=beforeRow U h b++[translated h b (b+4) i] := by
  have prev : ∃ x, Frames.Down ⟨V,i,d,mixed,0⟩ x ∧ Seen x := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp a with u|r
    · simp [start,mixed] at u
    exact Relation.TransGen.head'_iff.mp r
  obtain ⟨X,r,g⟩ := prev
  generalize q : Frames.State.mk V i d mixed 0=Y at r
  have eq := congrArg Frames.State.w q
  have k := congrArg Frames.State.k q
  cases r with
  | @jump A h b w l n =>
    have ew : w++[l]=mixed := eq.symm
    have en : n=0 := k.symm
    have el : l=.ptr 3 := by
      have := congrArg List.getLast? ew
      simpa [mixed] using this
    subst l
    have eqw : w=[.root] := List.append_cancel_right ew
    subst w n
    simp only [jumpTo,Frames.State.mk.injEq] at q
    obtain ⟨rfl,rfl,rfl,_⟩ := q
    refine ⟨A,h,b,g,?_,?_,?_⟩ <;>
      simp [beforeRow,translated,nextA,nextB,nextU,before,source,name,batch,rows,
        mixed,List.append_assoc]
  | close => simp [closeTo,mixed] at eq
  | pop m =>
    have := count_eq m
    have : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
    change 0=count m at k;omega
  | point m => exact (point_not_mixed (Seen.ready g) m eq.symm).elim

theorem Mixed.cut (a : Mixed V i d) :
    d=i+1 ∧ ∃ U h b,Seen ⟨U,h,b,mixed,1⟩ ∧ i=b+5 ∧
      V.drop (i-1)=[translated h b (b+4) i] := by
  obtain ⟨U,h,b,g,e,r,rfl⟩ := a.origin
  have ad : U.length+1=b := g.ready.addr
  have len : i-1=(beforeRow U h b).length := by
    simp [beforeRow,cell,mixed];omega
  exact ⟨r,U,h,b,g,e,by rw [len,List.drop_left]⟩

theorem Shape.first (z : Shape t h b c D) :
    ∃ T,D=pt h b::T ∨ D=Frames.face h b c::T := by
  induction z with
  | old r =>
    obtain ⟨n,f⟩ := r.level
    obtain ⟨T,e⟩ := starts_L (f n le_rfl)
    exact ⟨T,.inl e⟩
  | full | roots => exact ⟨_,.inl rfl⟩
  | bank | face => exact ⟨_,.inr rfl⟩
  | child _ _ i _ | save _ _ i _ | localW _ _ _ _ i | script _ _ _ i | short _ _ _ _ _ i =>
    obtain ⟨T,rfl|rfl⟩ := i
    · exact ⟨_,.inl rfl⟩
    exact ⟨_,.inr rfl⟩

theorem Mixed.outside (a : Mixed V i d) (p : V <+: W) :
    ∀ t h b, ¬Shape t h b i (W.drop (i-1)) := by
  obtain ⟨_,U,g,k,_,_,e⟩ := a.cut
  obtain ⟨T,rfl⟩ := p
  have bound : i-1≤V.length := by
    have l : V.length+1=d := (Seen.ready a).addr
    have := a.cut.1;omega
  rw [List.drop_append_of_le_length bound,e]
  intro t h b z
  obtain ⟨_,q|q⟩ := z.first <;> simp [translated,row,pt,face] at q

def ExitAt (P : Pat) (V : Pat) (i d : ℕ) (Z : Pat) :=
  AtMixed P V i d ∧ Restored V i P Z

theorem Terminal.exit (a : Terminal U h b V W E) :
    (∃ A i d Z, ExitAt (W++E) A i d Z ∧ i≤h ∧ d≤b) ∧
    (Ranked (W++E) ↔ ∀ A i d Z, ExitAt (W++E) A i d Z → i≤h → d≤b →
      Ranked (showAt Z i (Z.length+1) [])) := by
  obtain ⟨A,i,d,g,lo,hi⟩ := a.earlier
  obtain ⟨t,F,sh,eq⟩ := g.2
  have r := Seen.ready g.1
  obtain ⟨_,_,_,v,s,_⟩ := a.bounds
  have z := sh.finish r.low r.lt r.addr (eq ▸ v) (eq ▸ s)
  rw [←eq] at z
  exact ⟨⟨A,i,d,_,⟨g,z.1.choose_spec⟩,lo,hi⟩,
    fun k _ _ _ _ u _ _=>RawLiteralReach.Reaches.ranked u.2.2.2 k,
    fun k=>z.2.mpr fun Z u=>k _ _ _ _ ⟨g,u⟩ lo hi⟩

def Origin (P : Pat) (i d : ℕ) :=
  ∃ U h b V W E, Terminal U h b V W E ∧ P=W++E ∧ i≤h ∧ d≤b

def RestorationTest := ∀ P A i d Z, Origin P i d → ExitAt P A i d Z →
  Ranked (showAt Z i (Z.length+1) [])

def ReleaseTest := ∀ P A i d Z, Origin P i d → ExitAt P A i d Z →
  ∀ m, Ranked (run Z i (Z.length+1) [] (count m))

theorem stem_restoration : StemBareTerminalTest ↔ RestorationTest := by
  constructor
  · rintro t _ _ _ _ _ ⟨U,h,b,V,W,E,a,rfl,_,_⟩ e
    exact RawLiteralReach.Reaches.ranked e.2.2.2 (t U h b V a.1 W E a.2)
  intro t U h b V g W E e
  have a : Terminal U h b V W E := ⟨g,e⟩
  exact a.exit.2.mpr fun A i d Z u lo hi=>t _ _ _ _ _ ⟨U,h,b,V,W,E,a,rfl,lo,hi⟩ u

theorem stem_release : StemBareTerminalTest ↔ ReleaseTest := by
  rw [stem_restoration]
  exact forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun _=>
    forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun _=>
      forall_congr' fun e=>(open_root e.2.2.1).iff_rank

theorem four_release : FourTest ↔ ReleaseTest := four_stem_bare_terminal.trans stem_release

theorem release_bo (t : ReleaseTest) : Ranked AstraA.Named.bo :=
  higher_bo (four_higher.mp (four_release.mpr t))

theorem literal_release (p : Origin P i d) (e : ExitAt P V i d W) :
    d=i+1 ∧ History i V W ∧ (∀ t h b, ¬Shape t h b i (W.drop (i-1))) ∧
    ∀ m,Relation.TransGen (StepR rawStep) (run W i (W.length+1) [] (count m))
      (Stages.startTape 2) := by
  obtain ⟨U,h,b,A,X,Y,a,rfl,_⟩ := p
  refine ⟨e.1.1.cut.1,e.2.1,e.1.1.outside e.2.1.pre,fun m=>?_⟩
  have z := e.2.2.2.trans a.bounds.2.2.2.2.2
  have w := (open_root e.2.2.1).call m
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp z with eq|q
  · rw [eq];exact w
  exact w.trans q

theorem release_exists : ∃ P A i d Z,Origin P i d ∧ ExitAt P A i d Z := by
  obtain ⟨U,h,b,g⟩ := inhabited_cut
  obtain ⟨V,u⟩ := (to_root g 0).1
  obtain ⟨W,E,e⟩ := stem_bare_terminal_exists u
  have a : Terminal U h b V W E := ⟨u,e⟩
  obtain ⟨A,i,d,Z,r,lo,hi⟩ := a.exit.1
  exact ⟨_,_,_,_,_,⟨U,h,b,V,W,E,a,rfl,lo,hi⟩,r⟩

#print axioms Pure.eq
#print axioms turn_pre
#print axioms equal_length
#print axioms head_or_pure
#print axioms before_pure
#print axioms pure_jump
#print axioms rebase
#print axioms Terminal.earlier
#print axioms point_not_mixed
#print axioms Mixed.origin
#print axioms Mixed.cut
#print axioms Shape.first
#print axioms Mixed.outside
#print axioms Terminal.exit
#print axioms stem_restoration
#print axioms stem_release
#print axioms four_release
#print axioms release_bo
#print axioms literal_release
#print axioms release_exists
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
