import LogicUnity.Lanes.AstraA7.UnboundedDepth

/-! The retained B at the third-copy cut is an anchor of length one.
Ordinary tree children can be reduced above it. The current retained-stem
release rule requires at least three rows, so this reduction stops at the
singleton anchor or the anchor with one bare child. For the full RootTest
source, preserved active width makes the second terminal family sufficient. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
open Tree
variable {h b c d m : ℕ} {U V W D E : Pat} {w v : Word} {l : L} {t u x y : Tree}

inductive Stem : Tree → ℕ → ℕ → ℕ → Pat → Prop
  | base {h b c : ℕ} : Stem (leaf []) h b c [face h b c]
  | child {t u : Tree} {h b c : ℕ} {D E : Pat} :
      Stem t h b c D → Has u c (c+D.length) E → Stem (add t u) h b c (D++E)
  | arg {t : Tree} {h b c : ℕ} {D : Pat} {w : Word} :
      Stem t h b c D → 3≤D.length → Local D.length w → w≠[] →
      Stem (localArg t (word D.length w)) h b c (block c D w)

theorem Stem.positive (a : Stem t h b c D) : 0<D.length := by
  induction a with
  | base => simp
  | child _ _ ih => rw [List.length_append];omega
  | arg _ _ _ _ ih => rw [block_length];omega

theorem Stem.small (a : Stem t h b c D) (small : D.length<3) :
    t=leaf [] ∧ D=[face h b c] := by
  cases a with
  | base => exact ⟨rfl,rfl⟩
  | child _ r => have := r.wide;rw [List.length_append] at small;omega
  | arg _ big _ _ => rw [block_length] at small;omega

theorem Stem.acc (a : Stem t h b c D) : Acc Less t := by
  induction a with
  | base => exact leaf_acc (Saved.accessible (by simp [Legal]))
  | child _ r ih => exact cons_acc ih r.acc
  | arg _ big s _ ih => exact resume_acc ih (local_acc s big)

theorem Stem.map (a : Stem t h b c D) {f : ℕ→ℕ}
    (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,c≤x → f x=x+d) :
    Stem t (f h) (f b) (c+d) (D.map (mapRow f)) := by
  induction a with
  | @base h b c =>
    have eq : ([face h b c] : Pat).map (mapRow f)=[face (f h) (f b) (c+d)] := by
      simp [face,mapRow,fix,up c le_rfl,up (c+1) (by omega),Nat.add_right_comm]
    rw [eq];exact .base
  | @child t u h b c D E a r ih =>
    rw [List.map_append]
    apply Stem.child (ih up)
    rw [List.length_map,Nat.add_right_comm,←up c le_rfl]
    exact r.map fix (fun _ q=>up _ (by omega))
  | @arg t h b c D w a big s ne ih =>
    have eq : (Saved.arg 3 c (c+D.length) w).map (mapRow f)=
        Saved.arg 3 (c+d) (c+D.length+d) (w.map (ren id)) := by
      apply map_arg fix (fun _ q=>up _ (by omega)) _ (s.legal big)
      intro z _
      simp only [id,addr]
      split
      · exact fix _ le_rfl
      rw [up _ (by omega)];omega
    have rid : ren id=id := funext fun l=>RawPairWords.ren_id_of (fun _=>rfl) l
    rw [block,List.map_append,eq,rid,List.map_id,
      show c+D.length+d=c+d+D.length by omega]
    simpa only [block,List.length_map] using Stem.arg (ih up)
      (by simpa only [List.length_map] using big)
      (by simpa only [List.length_map] using s) ne

theorem Stem.shift (a : Stem t h b c D) (hh : 3<h) (hb : h<b) (bc : b<c) (d : ℕ) :
    Stem t h b (c+d) (D.map (mapRow (sh c d))) := by
  have r := a.map (f:=sh c d) (d:=d)
    (by intros;unfold sh;split <;> omega) (fun _ q=>if_neg (not_lt.mpr q))
  rwa [show sh c d h=h from if_pos (by omega),show sh c d b=b from if_pos bc] at r

theorem Stem.copies (a : Stem t h b c D) (r : Has u c (c+D.length) E)
    (hc : 3<c) (n : ℕ) :
    Stem (repeatChild t u n) h b c (D++RawTransientClosure.copies (c+D.length) E n) := by
  induction n with
  | zero => simpa [repeatChild,RawTransientClosure.copies] using a
  | succ n ih =>
    rw [repeatChild,RawTransientClosure.copies,←List.append_assoc]
    apply Stem.child ih
    rw [List.length_append,copies_len,←Nat.add_assoc]
    exact r.shift hc (by have := a.positive;omega) _

def StemStop (t : Tree) := t=leaf [] ∨ t=add (leaf []) (leaf [])

theorem Stem.shapes (a : Stem t h b c D) (stop : StemStop t) :
    D=[face h b c] ∨ D=[face h b c]++chunk c (c+1) [] := by
  rcases stop with rfl|rfl
  · cases a;exact .inl rfl
  cases a with
  | child a r =>
    cases a
    cases r
    exact .inr rfl

def StemResult (t : Tree) (U : Pat) (h b c : ℕ) (P : Pat) :=
  ∃ u E n, Less u t ∧ Stem u h b c E ∧ 3≤E.length ∧ P=U++RawTransientClosure.copies c E (n+1)

def StemProgress (t : Tree) (U : Pat) (h b c : ℕ) (D : Pat) :=
  ∃ Q, Branch (U++D) Q ∧ ∀ m, StemResult t U h b c (Q m)

theorem Stem.once (a : Less u t) (r : Stem u h b c D) (big : 3≤D.length) :
    StemResult t U h b c (U++D) :=
  ⟨u,D,0,a,r,big,by rw [copies_one]⟩

theorem Stem.smaller (a : Stem t h b c D) (big : 3≤D.length) (s : Local D.length v)
    (r : Short (word D.length v) w) :
    ∃ u, Less u (localArg t w) ∧ Stem u h b c (block c D v) := by
  by_cases e : v=[]
  · exact ⟨_,.done,by simpa [e,block,Saved.arg] using a⟩
  exact ⟨_,.resume r,.arg a big s e⟩

theorem Stem.local_step (a : Stem t h b c D) (f : Tower.Ready U c D (w++[l])) :
    StemProgress (localArg t (word D.length (w++[l]))) U h b c (block c D (w++[l])) := by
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
      exact ⟨u,_,count m,r,s,by rw [block_length];omega,by rw [count_eq]⟩
    refine ⟨_,internal f hp,fun m=>?_⟩
    obtain ⟨u,r,s⟩ := a.smaller big (s.rep_ok hp m)
      (by rw [rep_eq big hp];exact repeat_short _ (by omega) _)
    exact Stem.once r s (by rw [block_length];omega)
  | pair q p =>
    have hp := z.2.2
    refine ⟨_,pair f hp,fun m=>?_⟩
    obtain ⟨u,r,s⟩ := a.smaller big (s.put_ok hp z.2.1)
      (by rw [put_eq big hp];exact attach_short _ _ (by omega))
    exact Stem.once r s (by rw [block_length];omega)

theorem Stem.child_step (a : Stem t h b c D) (hc : 3<c)
    (r : Progress u (U++D) c (c+D.length) E) :
    StemProgress (add t u) U h b c (D++E) := by
  obtain ⟨Q,f,g⟩ := r
  refine ⟨Q,by rw [←List.append_assoc];exact f,fun m=>?_⟩
  obtain ⟨y,F,n,d,r,e⟩ := g m
  rw [e,List.append_assoc]
  exact Stem.once (.siblings _ d) (a.copies r hc _) (by
    have wide := r.wide
    simp only [List.length_append,copies_len,Nat.mul_succ]
    omega)

theorem Stem.return_step (a : Stem t h b c D) (big : 3≤D.length)
    (hc : 3<c) (ad : U.length+1=c)
    (v : Valid (U++(D++chunk c (c+D.length) [])))
    (s : Stable (U++(D++chunk c (c+D.length) []))) :
    StemProgress (add t (leaf [])) U h b c (D++chunk c (c+D.length) []) := by
  rw [←List.append_assoc] at v s
  have f : Fit (U++D) c (c+D.length) [] :=
    ⟨hc,by omega,by rw [List.length_append];omega,by simp [Legal],v,s⟩
  refine ⟨_,by rw [←List.append_assoc];exact open_root f,fun m=>?_⟩
  rw [←give_eq]
  have g := give_ok D big m
  exact Stem.once (.release (local_acc g big)) (.arg a big g (by simp [give]))
    (by rw [block_length];omega)

theorem Stem.advance (a : Stem t h b c D) (hc : 3<c) (ad : U.length+1=c)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    StemStop t ∨ StemProgress t U h b c D := by
  cases a with
  | base => exact .inl (.inl rfl)
  | @arg t h b c D w a big g ne =>
    rcases RawPairWords.nil_or_snoc w with e|⟨w,l,rfl⟩
    · contradiction
    exact .inr (a.local_step ⟨hc,big,ad,g,v,s⟩)
  | @child t u h b c D E a r =>
    have pos := a.positive
    rcases Nest.advance (U:=U++D) r hc (by omega) (by rw [List.length_append];omega)
      (by rw [List.append_assoc];exact v) (by rw [List.append_assoc];exact s)
      with ⟨rfl,rfl⟩|p
    · by_cases big : 3≤D.length
      · exact .inr (a.return_step big hc ad v s)
      obtain ⟨rfl,rfl⟩ := a.small (by omega)
      exact .inl (.inr rfl)
    exact .inr (a.child_step hc p)

inductive StemHistory (h b : ℕ) (U : Pat) : Pat → Prop
  | nil : StemHistory h b U U
  | snoc {V D : Pat} {t : Tree} :
      StemHistory h b U V → Stem t h b (V.length+1) D → StemHistory h b U (V++D)

theorem StemHistory.pre (a : StemHistory h b U V) : U <+: V := by
  induction a with
  | nil => simp
  | snoc _ _ ih => exact ih.trans (List.prefix_append ..)

theorem StemHistory.trans (a : StemHistory h b U V) (r : StemHistory h b V W) :
    StemHistory h b U W := by
  induction r with
  | nil => exact a
  | snoc _ r ih => exact .snoc ih r

theorem StemHistory.rep (a : Stem t h b c D) (hh : 3<h) (hb : h<b) (bc : b<c)
    (ad : U.length+1=c) (n : ℕ) : StemHistory h b U (U++RawTransientClosure.copies c D n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using (StemHistory.nil : StemHistory h b U U)
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    apply StemHistory.snoc ih (t:=t)
    rw [List.length_append,copies_len,show U.length+D.length*n+1=c+D.length*n by omega]
    exact a.shift hh hb bc _

def StemEnds (U : Pat) (h b : ℕ) (P V E : Pat) :=
  StemHistory h b U V ∧ (∃ t,StemStop t ∧ Stem t h b (V.length+1) E) ∧
  Valid (V++E) ∧ Stable (V++E) ∧ Calls (V++E) P

theorem Stem.reduce (a : Stem t h b c D) (hh : 3<h) (hb : h<b) (bc : b<c)
    (ad : U.length+1=c) (v : Valid (U++D)) (s : Stable (U++D)) :
    (∃ V E, StemEnds U h b (U++D) V E) ∧
    (Ranked (U++D) ↔ ∀ V E, StemEnds U h b (U++D) V E → Ranked (V++E)) := by
  induction a.acc generalizing U c D with
  | intro t _ ih =>
    have fw : Ranked (U++D) → ∀ V E,StemEnds U h b (U++D) V E → Ranked (V++E) :=
      fun r _ _ z=>RawLiteralReach.Reaches.ranked z.2.2.2.2 r
    rcases a.advance (by omega) ad v s with stop|⟨Q,f,g⟩
    · have z : StemEnds U h b (U++D) U D :=
        ⟨.nil,⟨t,stop,by rw [ad];exact a⟩,v,s,.refl⟩
      exact ⟨⟨U,D,z⟩,fw,fun all=>all _ _ z⟩
    have subcase (m) : (∃ V E,StemEnds U h b (U++D) V E) ∧
        ((∀ V E,StemEnds U h b (U++D) V E → Ranked (V++E)) → Ranked (Q m)) := by
      obtain ⟨u,B,n,d,r,size,eq⟩ := g m
      let Z := U++RawTransientClosure.copies c B n
      let C := B.map (mapRow (sh c (B.length*n)))
      have q : Q m=Z++C := by rw [eq,RawTransientClosure.copies,←List.append_assoc]
      have pre : StemHistory h b U Z := StemHistory.rep r hh hb bc ad _
      have adr : Z.length+1=c+B.length*n := by unfold Z;rw [List.length_append,copies_len];omega
      obtain ⟨v',s'⟩ := f.post v s m
      rw [q] at v' s' ⊢
      have extend (V E) (z : StemEnds Z h b (Z++C) V E) : StemEnds U h b (U++D) V E := by
        have path := (f.call m).to_reflTransGen
        rw [q] at path
        exact ⟨pre.trans z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.trans path⟩
      obtain ⟨⟨V,E,z⟩,j⟩ := ih u d (r.shift hh hb bc (B.length*n)) (by omega) adr v' s'
      exact ⟨⟨V,E,extend V E z⟩,fun all=>j.mpr fun V E z=>all V E (extend _ _ z)⟩
    exact ⟨(subcase 0).1,fw,fun all=>f.iff_rank.mpr fun m=>(subcase m).2 all⟩

/-- The active stem is wide at every chosen successor. Restricting the
terminal test to a bare child is therefore exact for wide sources. This is
stronger than the recovered two-shape reduction. -/
def StemBareEnds (U : Pat) (h b : ℕ) (P V E : Pat) :=
  StemEnds U h b P V E ∧
    E=[face h b (V.length+1)]++chunk (V.length+1) (V.length+1+1) []

theorem Stem.reduce_wide (a : Stem t h b c D) (big : 3≤D.length)
    (hh : 3<h) (hb : h<b) (bc : b<c) (ad : U.length+1=c)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    (∃ V E, StemBareEnds U h b (U++D) V E) ∧
    (Ranked (U++D) ↔ ∀ V E, StemBareEnds U h b (U++D) V E → Ranked (V++E)) := by
  induction a.acc generalizing U c D with
  | intro t _ ih =>
    have fw : Ranked (U++D) → ∀ V E,StemBareEnds U h b (U++D) V E → Ranked (V++E) :=
      fun r _ _ z=>RawLiteralReach.Reaches.ranked z.1.2.2.2.2 r
    rcases a.advance (by omega) ad v s with stop|⟨Q,f,g⟩
    · have shape : D=[face h b c]++chunk c (c+1) [] := by
        rcases a.shapes stop with eq|eq
        · rw [eq,List.length_singleton] at big;omega
        exact eq
      have z : StemBareEnds U h b (U++D) U D :=
        ⟨⟨.nil,⟨t,stop,by rw [ad];exact a⟩,v,s,.refl⟩,by rw [ad];exact shape⟩
      exact ⟨⟨U,D,z⟩,fw,fun all=>all _ _ z⟩
    have subcase (m) : (∃ V E,StemBareEnds U h b (U++D) V E) ∧
        ((∀ V E,StemBareEnds U h b (U++D) V E → Ranked (V++E)) → Ranked (Q m)) := by
      obtain ⟨u,B,n,d,r,size,eq⟩ := g m
      let Z := U++RawTransientClosure.copies c B n
      let C := B.map (mapRow (sh c (B.length*n)))
      have q : Q m=Z++C := by rw [eq,RawTransientClosure.copies,←List.append_assoc]
      have pre : StemHistory h b U Z := StemHistory.rep r hh hb bc ad _
      have adr : Z.length+1=c+B.length*n := by unfold Z;rw [List.length_append,copies_len];omega
      obtain ⟨v',s'⟩ := f.post v s m
      rw [q] at v' s' ⊢
      have extend (V E) (z : StemBareEnds Z h b (Z++C) V E) :
          StemBareEnds U h b (U++D) V E := by
        have path := (f.call m).to_reflTransGen
        rw [q] at path
        exact ⟨⟨pre.trans z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.1,
          z.1.2.2.2.2.trans path⟩,z.2⟩
      obtain ⟨⟨V,E,z⟩,j⟩ := ih u d (r.shift hh hb bc (B.length*n))
        (by simpa only [List.length_map] using size) (by omega) adr v' s'
      exact ⟨⟨V,E,extend V E z⟩,fun all=>j.mpr fun V E z=>all V E (extend _ _ z)⟩
    exact ⟨(subcase 0).1,fw,fun all=>f.iff_rank.mpr fun m=>(subcase m).2 all⟩

theorem Stem.extend (a : Stem t h b c D) (ad : U.length+1=c) (f : Forest c (U++D) V) :
    ∃ E, V=U++E ∧ D<+:E ∧ ∃ u,Stem u h b c E := by
  induction f with
  | nil => exact ⟨_,rfl,by simp,_,a⟩
  | @snoc V F u _ r ih =>
    obtain ⟨E,rfl,p,y,g⟩ := ih
    rw [List.length_append,show U.length+E.length+1=c+E.length by omega] at r
    exact ⟨E++F,List.append_assoc ..,p.trans (List.prefix_append ..),_,.child g r⟩

theorem Back.stem (a : Back U h b V) :
    ∃ t D, Stem t h b (slotB b) D ∧
      showAt V (slotB b) (V.length+1) []=prior U h b++D := by
  have ad : U.length+1=b := (Seen.ready a.1).addr
  have adr : (prior U h b).length+1=slotB b := by simp [prior,slotB];omega
  obtain ⟨E,e,_,t,r⟩ := Stem.extend (Stem.base : Stem (leaf []) h b (slotB b) [face h b (slotB b)])
    adr a.2.choose_spec.1
  refine ⟨add t (leaf []),E++chunk (slotB b) (slotB b+E.length) [],.child r (.base (by simp [Legal])),?_⟩
  rw [e,showAt,List.length_append,
    show (prior U h b).length+E.length+1=slotB b+E.length by omega,List.append_assoc]

theorem Back.stem_width (a : Back U h b V)
    (eq : showAt V (slotB b) (V.length+1) []=prior U h b++D) : 4≤D.length := by
  have pre := a.2.choose_spec.1.pre.length_le
  have len := congrArg List.length eq
  change (prior U h b++[face h b (slotB b)]).length≤V.length at pre
  simp only [List.length_append,List.length_singleton] at pre
  simp only [showAt,List.length_append,clen,List.length_nil,Nat.add_zero] at len
  omega

def StemTerminalTest := ∀ U h b V, Back U h b V → ∀ W E,
  StemEnds (prior U h b) h b (showAt V (slotB b) (V.length+1) []) W E → Ranked (W++E)

theorem stem_terminal_shapes {P : Pat} (a : StemEnds U h b P V E) :
    E=[face h b (V.length+1)] ∨
      E=[face h b (V.length+1)]++chunk (V.length+1) (V.length+1+1) [] :=
  a.2.1.choose_spec.2.shapes a.2.1.choose_spec.1

theorem root_stem_terminal : RootTest ↔ StemTerminalTest := by
  constructor
  · intro all U h b V a W E endp
    exact RawLiteralReach.Reaches.ranked endp.2.2.2.2 (all U h b V a)
  intro all U h b V a
  obtain ⟨t,D,r,eq⟩ := a.stem
  have f := Back.fit a
  have ready := Seen.ready a.1
  have adr : (prior U h b).length+1=slotB b := by
    have := ready.addr;simp [prior,slotB];omega
  have reduced := r.reduce ready.low ready.lt (by unfold slotB;omega) adr (eq ▸ f.v) (eq ▸ f.s)
  rw [eq]
  exact reduced.2.mpr fun W E e=>all U h b V a W E (by rwa [eq])

/-- The terminal predicate is inhabited for every source in RootTest. -/
theorem stem_terminal_exists (a : Back U h b V) :
    ∃ W E, StemEnds (prior U h b) h b (showAt V (slotB b) (V.length+1) []) W E := by
  obtain ⟨t,D,r,eq⟩ := a.stem
  have f := Back.fit a
  have ready := Seen.ready a.1
  have adr : (prior U h b).length+1=slotB b := by
    have := ready.addr;simp [prior,slotB];omega
  rw [eq]
  exact (r.reduce ready.low ready.lt (by unfold slotB;omega) adr (eq ▸ f.v) (eq ▸ f.s)).1

/-- Terminal reductions retain literal reachability, validity and stability. -/
theorem stem_terminal_literal (a : Back U h b V)
    (e : StemEnds (prior U h b) h b (showAt V (slotB b) (V.length+1) []) W E) :
    Valid (W++E) ∧ Stable (W++E) ∧ Calls (W++E) (Stages.startTape 2) := by
  obtain ⟨cut,m,r⟩ := a
  exact ⟨e.2.2.1,e.2.2.2.1,e.2.2.2.2.trans
    (r.2.2.trans (((enter_branch cut).1.call m).to_reflTransGen.trans (cut_path cut)))⟩

theorem four_stem_terminal : FourTest ↔ StemTerminalTest :=
  four_iff.symm.trans (cut_iff.trans (enter_iff.trans (root_iff.trans root_stem_terminal)))

/-- Only the retained face with one bare child needs to be ranked separately.
The family still carries arbitrary saved histories. -/
def StemBareTerminalTest := ∀ U h b V, Back U h b V → ∀ W E,
  StemBareEnds (prior U h b) h b (showAt V (slotB b) (V.length+1) []) W E → Ranked (W++E)

theorem stem_bare_terminal_exists (a : Back U h b V) :
    ∃ W E, StemBareEnds (prior U h b) h b
      (showAt V (slotB b) (V.length+1) []) W E := by
  obtain ⟨t,D,r,eq⟩ := a.stem
  have f := Back.fit a
  have ready := Seen.ready a.1
  have adr : (prior U h b).length+1=slotB b := by
    have := ready.addr;simp [prior,slotB];omega
  rw [eq]
  exact (r.reduce_wide (by have := a.stem_width eq;omega) ready.low ready.lt
    (by unfold slotB;omega) adr (eq ▸ f.v) (eq ▸ f.s)).1

theorem root_stem_bare_terminal : RootTest ↔ StemBareTerminalTest := by
  constructor
  · intro all U h b V a W E endp
    exact RawLiteralReach.Reaches.ranked endp.1.2.2.2.2 (all U h b V a)
  intro all U h b V a
  obtain ⟨t,D,r,eq⟩ := a.stem
  have f := Back.fit a
  have ready := Seen.ready a.1
  have adr : (prior U h b).length+1=slotB b := by
    have := ready.addr;simp [prior,slotB];omega
  have reduced := r.reduce_wide (by have := a.stem_width eq;omega) ready.low ready.lt
    (by unfold slotB;omega) adr (eq ▸ f.v) (eq ▸ f.s)
  rw [eq]
  exact reduced.2.mpr fun W E e=>all U h b V a W E (by rwa [eq])

theorem four_stem_bare_terminal : FourTest ↔ StemBareTerminalTest :=
  four_iff.symm.trans (cut_iff.trans (enter_iff.trans (root_iff.trans root_stem_bare_terminal)))

#print axioms Stem.positive
#print axioms Stem.small
#print axioms Stem.acc
#print axioms Stem.map
#print axioms Stem.shift
#print axioms Stem.copies
#print axioms Stem.shapes
#print axioms Stem.once
#print axioms Stem.smaller
#print axioms Stem.local_step
#print axioms Stem.child_step
#print axioms Stem.return_step
#print axioms Stem.advance
#print axioms StemHistory.pre
#print axioms StemHistory.trans
#print axioms StemHistory.rep
#print axioms Stem.reduce
#print axioms Stem.reduce_wide
#print axioms Stem.extend
#print axioms Back.stem
#print axioms Back.stem_width
#print axioms stem_terminal_shapes
#print axioms root_stem_terminal
#print axioms stem_terminal_exists
#print axioms stem_terminal_literal
#print axioms four_stem_terminal
#print axioms stem_bare_terminal_exists
#print axioms root_stem_bare_terminal
#print axioms four_stem_bare_terminal
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
