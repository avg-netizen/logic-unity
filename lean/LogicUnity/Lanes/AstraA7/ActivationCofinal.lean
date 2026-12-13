import LogicUnity.Lanes.AstraA7.ActivationRestore

/-! The archive in the final test can be required to start with
arbitrarily many shifted copies of one segment. This uses cofinality
at the first pointer that actually reads the translated root. -/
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

variable {A Z Q : Pat} {j k N : ℕ}

theorem first_read (hc : 8≤ i) (ad : U.length+1=i) (sz : D.length=k+1)
    (g : Near k w) (pre : [.ptr 7] <+: w)
    (v : Valid (U++narrow k i D w)) (s : Stable (U++narrow k i D w)) :
    ∃ z,Near k z ∧ Valid (U++narrow k i D (z++[.ptr 7])) ∧
      Stable (U++narrow k i D (z++[.ptr 7])) ∧
      Pick (U++narrow k i D w) (U++narrow k i D (z++[.ptr 7])) := by
  suffices ∀ x,Acc Short x → ∀ w, word (k+4) w=x → Near k w → [.ptr 7] <+: w →
      Valid (U++narrow k i D w) → Stable (U++narrow k i D w) →
      ∃ z,Near k z ∧ Valid (U++narrow k i D (z++[.ptr 7])) ∧
        Stable (U++narrow k i D (z++[.ptr 7])) ∧
        Pick (U++narrow k i D w) (U++narrow k i D (z++[.ptr 7])) from
    this _ (script_word_acc g.legal (k+4)) _ rfl g pre v s
  intro x ax
  induction ax with
  | intro x _ ih =>
    rintro w rfl g pre v s
    rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
    · simp at pre
    by_cases eq : l=.ptr 7
    · subst l;exact ⟨_,g.left,v,s,.refl,id⟩
    have p : [L.ptr 7] <+: w := by
      apply List.prefix_of_prefix_length_le pre (List.prefix_append ..)
      cases w with
      | nil => simp [Ne.symm eq] at pre
      | cons => simp
    have z := g l (List.mem_append_right _ (List.mem_singleton_self _))
    have step : ∃ B : ℕ→Word,Branch (U++narrow k i D (w++[l])) (fun m=>U++narrow k i D (B m)) ∧
        ∀ m, Near k (B m) ∧ w <+: B m ∧ Short (word (k+4) (B m)) (word (k+4) (w++[l])) := by
      have ew : word (k+4) (w++[l])=word (k+4) w++[l] := by simp [word]
      rw [ew]
      cases l with
      | root => exact False.elim z
      | ptr j =>
        rcases z with rfl|hp
        · contradiction
        refine ⟨fun m=>rep (k+4) w j m,narrow_internal ad hc sz g hp v s,fun m=>
          ⟨g.left.rep_ok hp m,(Tower.keep _ _ 0 _ m).1,?_⟩⟩
        rw [rep_eq (by omega : 3≤k+4) hp]
        exact repeat_short _ (by omega) _
      | pair q j =>
        have hp := z.2.2
        refine ⟨fun _=>put (k+4) w q j,narrow_pair ad hc sz g hp v s,fun m=>
          ⟨g.left.put_ok hp z.2.1,(Tower.keep _ _ _ _ m).2,?_⟩⟩
        rw [put_eq (by omega : 3≤k+4) hp]
        exact attach_short _ _ (by omega)
    obtain ⟨B,f,h⟩ := step
    obtain ⟨m,r⟩ := select f
    obtain ⟨a,b,d⟩ := h m
    obtain ⟨v',s'⟩ := f.post v s m
    obtain ⟨z,u,l,j,k⟩ := ih _ d _ rfl a (p.trans b) v' s'
    exact ⟨_,u,l,j,r.trans k⟩

def Repeated (N : ℕ) (U : Pat) (h b c : ℕ) (Z : Pat) :=
  ∃ t D n, Segment h b c t (U.length+1) D ∧ N≤n ∧
    Archive h b c (U++copies (U.length+1) D n) Z

theorem force_read (a : Segment h b c t i D) (hb : h<b) (bc : b<c) (ci : c< i)
    (hi : 8≤ i) (ad : U.length+1=i) (sz : D.length=k+1) (g : Near k w)
    (v : Valid (U++narrow k i D (w++[.ptr 7]))) (s : Stable (U++narrow k i D (w++[.ptr 7])))
    (N : ℕ) :
    let P := U++narrow k i D (w++[.ptr 7])
    ∃ Z,Exposes U h b c P Z ∧ Repeated N U h b c Z ∧ (Ranked (exposed Z h b c) → Ranked P) := by
  intro P
  let B := narrow k i D w
  have sh : ∃ u,Segment h b c u i B := by
    by_cases e : w=[]
    · exact ⟨_,by simpa [B,e,narrow,arg] using a⟩
    exact ⟨_,.resume a sz g e⟩
  obtain ⟨u,r⟩ := sh
  let Q (m) := U++copies i B (2^(m+1))
  have e (m) : rawStep P m=some (Q m) := by
    have eq : P=U++B++[pt i (i+(k+1)+w.length)] := by
      simp [P,B,narrow,append,arg,letter,addr,List.append_assoc,show i-3+3=i by omega]
    change Valid P at v
    rw [eq] at v ⊢
    erw [(node_run (p:=i) (by omega) v m).2,show i-1=U.length by omega,
      List.take_left,List.drop_left]
  have ca : Raw.case P=.limit := by
    have q := e 1
    cases z : Raw.case P <;> simp [rawStep,z] at q ⊢
  have br := limit_branch e
  obtain ⟨m,j⟩ := select br
  let l := m+N
  have rr : Ranked (Q l) → Ranked P :=
    fun z=>j.2 (RawLimitCofinal.child_mono v s ca (show m≤l by unfold l;omega) (e m) (e l) z)
  let n := count l
  have big : N≤n := by
    have := Nat.lt_two_pow_self (n:=l+1)
    have eq := count_eq l
    unfold n l at *
    omega
  let A := U++copies i B n
  let C := B.map (mapRow (sh i (B.length*n)))
  have q : Q l=A++C := by unfold Q A C n;rw [←count_eq,RawTransientClosure.copies,List.append_assoc]
  have adr : A.length+1=i+B.length*n := by unfold A;rw [List.length_append,copies_len];omega
  obtain ⟨v',s'⟩ := br.post v s l
  have path := (br.call l).to_reflTransGen
  rw [q] at v' s' path rr
  have x := (r.shift hb bc ci hi (B.length*n)).finish hb bc (by omega) (by omega) adr v' s'
  obtain ⟨Z,z,y⟩ := choose_one (out:=fun Z=>exposed Z h b c) x.1 x.2.mpr
  have hist := Archive.rep r hb bc ci hi ad n
  refine ⟨Z,⟨hist.trans z.1,z.2.1,z.2.2.1,z.2.2.2.trans path⟩,?_,rr ∘ y⟩
  exact ⟨u,B,n,by rw [ad];exact r,big,by rw [ad];exact z.1⟩

theorem forced_exposure (a : Seen ⟨U,h,b,mixed,1⟩)
    (r : History (b+5) (beforeRow U h b++[translated h b (b+4) (b+5)]) V)
    (f : Fit V (b+5) (V.length+1) []) (N : ℕ) :
    let P := showAt V (b+5) (V.length+1) []
    ∃ Z, Exposes (beforeRow U h b) h b (b+4) P Z ∧
      Repeated N (beforeRow U h b) h b (b+4) Z ∧ (Ranked (exposed Z h b (b+4)) → Ranked P) := by
  have y : Frames.Ready U h b mixed 1 := a.ready
  have hh := y.low
  have hb := y.lt
  have ad : (beforeRow U h b).length+1=b+5 := by
    have := y.addr;simp [beforeRow,cell,mixed];omega
  have base : Segment h b (b+4) single (b+5) [translated h b (b+4) (b+5)] := .base
  obtain ⟨_,F,z,rfl⟩ := base.extend ad r
  obtain ⟨k,sz⟩ := Nat.exists_eq_succ_of_ne_zero z.pos.ne'
  have hi : 8≤b+5 := by omega
  have br := open_root f
  obtain ⟨m,pick⟩ := select br
  obtain ⟨v,s⟩ := br.post f.v f.s m
  have eq : (beforeRow U h b++F).length+1=b+5+(k+1) := by rw [List.length_append];omega
  rw [eq,←send_eq k hi] at v s pick
  obtain ⟨w,g,v',s',p⟩ := first_read hi ad sz (send_ok k m)
    (by exact ⟨_,rfl⟩) v s
  obtain ⟨Z,e,u,x⟩ := force_read z hb (by omega) (by omega) hi ad sz g v' s' N
  have path := pick.trans p
  rw [←eq] at path
  exact ⟨Z,⟨e.1,e.2.1,e.2.2.1,e.2.2.2.trans path.1⟩,u,path.2 ∘ x⟩

def CofinalTest (N : ℕ) := ∀ U h b Z, Source U h b Z →
  Repeated N (beforeRow U h b) h b (b+4) Z → ∀ m A,
  Restored Z (b+4) (recallOutput Z b m) A → Ranked (showAt A (b+4) (A.length+1) [])

theorem stem_cofinal (N : ℕ) : StemBareTerminalTest ↔ CofinalTest N := by
  constructor
  · intro t U h b Z a _
    exact stem_face_history.mp t U h b Z a
  intro t
  apply stem_restoration.mpr
  intro P A i d W p e
  obtain ⟨U,h,b,g,rfl,rfl,rfl⟩ := e.1.1.origin
  obtain ⟨Z,r,u,k⟩ := forced_exposure g e.2.1 e.2.2.1 N
  have a : Source U h b Z := ⟨g,P,W,p,e,r⟩
  exact k (a.branch.2.iff_rank.mpr fun m=>(a.restore m).2.mpr (t _ _ _ _ a u m))

theorem four_cofinal (N : ℕ) : FourTest ↔ CofinalTest N :=
  four_stem_bare_terminal.trans (stem_cofinal N)

theorem cofinal_bo (t : CofinalTest N) : Ranked AstraA.Named.bo :=
  higher_bo (four_higher.mp ((four_cofinal N).mpr t))

theorem cofinal_exists :
    ∃ U h b, Seen ⟨U,h,b,mixed,1⟩ ∧ ∀ N,∃ Z, Source U h b Z ∧
      Repeated N (beforeRow U h b) h b (b+4) Z ∧
      ∀ m,∃ A, Restored Z (b+4) (recallOutput Z b m) A ∧
        Relation.TransGen (StepR rawStep) (showAt A (b+4) (A.length+1) []) (Stages.startTape 2) := by
  obtain ⟨P,V,i,d,W,p,e⟩ := release_exists
  obtain ⟨U,h,b,g,rfl,rfl,rfl⟩ := e.1.1.origin
  refine ⟨U,h,b,g,fun N=>?_⟩
  obtain ⟨Z,r,u,_⟩ := forced_exposure g e.2.1 e.2.2.1 N
  have a : Source U h b Z := ⟨g,P,W,p,e,r⟩
  refine ⟨Z,a,u,fun m=>?_⟩
  obtain ⟨A,k⟩ := (a.restore m).1
  refine ⟨A,k,?_⟩
  have path : Relation.TransGen (StepR rawStep) (recallOutput Z b m) (Stages.startTape 2) :=
    (a.output m).2.2.2
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp k.2.2 with eq|q
  · rw [←eq];exact path
  exact q.trans path

/-- The mixed pointer row excludes all earlier Shape cuts up to b,
even after the two successive restorations. -/
def LowSix (D : Pat) := ∀ r∈D,r.1.length=6 → 0∈r.1

theorem LowSix.append (a : LowSix D) (z : LowSix E) : LowSix (D++E) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (a r) (z r)

theorem low_arg (h b i w) : LowSix (arg h b i w) := by
  induction w generalizing i with
  | nil => simp [arg,LowSix]
  | cons l w ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · cases l <;> simp [letter,rt,pt,face]
    exact ih _ _ hr

theorem low_panel (h b c r) : LowSix (panel h b c r) := by
  induction r with
  | zero => simp [LowSix,panel,roots,cell,rows,face]
  | succ r ih =>
    rw [panel_succ]
    exact ih.append (by simp [LowSix,row])

theorem low_full (h b r n) : LowSix (fullBlock h b r n) := by
  have u (k) : LowSix (batch h b (roots (r+1)) k) := by
    induction k with
    | zero => simp [LowSix,batch]
    | succ k ih => exact ih.append (low_panel _ _ _ _)
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · simp [pt]
  exact u _ _ hx

theorem low_tree {r} (a : Has r h b D) : LowSix D := by
  induction a with
  | base => exact LowSix.append (by simp [LowSix,body,pt,face,row]) (low_arg _ _ _ _)
  | child _ _ i j => exact i.append j
  | arg _ _ _ i => exact i.append (low_arg _ _ _ _)

theorem Shape.low (a : Shape t h b c D) : LowSix D := by
  induction a with
  | old g => exact low_tree g
  | @roots h b n => exact low_full h b 0 (n+1)
  | full => exact low_full _ _ _ _
  | bank => exact low_panel _ _ _ _
  | face => simp [LowSix,Frames.face]
  | child _ _ i j | save _ _ i j => exact i.append j
  | localW _ _ _ _ i | short _ _ _ _ _ i | script _ _ _ i =>
    exact i.append (low_arg _ _ _ _)

theorem Source.no_earlier_shape (a : Source U h b Z)
    (r : Restored Z (b+4) (recallOutput Z b m) A) (j : ℕ) (le : j≤b) :
    ∀ t g k, ¬Shape t g k j (A.drop (j-1)) := by
  have f : Frames.Ready U h b mixed 1 := a.1.ready
  have ad := f.addr
  have hh := f.low
  have hb := f.lt
  obtain ⟨T,e⟩ := (source_pre U h b).trans (a.path.1.pre.trans r.1.pre)
  have pre : A.drop (b-1) <:+ A.drop (j-1) := by
    have l : b-1=j-1+(b-1-(j-1)) := by omega
    rw [l,←List.drop_drop]
    exact List.drop_suffix _ _
  let x := row h b (b+1) (b+3) (.ptr 3)
  have hx : x∈A.drop (b-1) := by
    rw [←e,show b-1=U.length by omega,List.append_assoc,List.drop_left]
    apply List.mem_append_left
    simp [sourceBlock,batch,cell,rows,mixed,x]
  intro t g k z
  have bad := z.low x (pre.subset hx) rfl
  simp [x,row] at bad
  omega


theorem Shape.leading (z : Shape t h b c D) (eq : b=c) :
    ∃ T,D=pt h b::T := by
  induction z with
  | old r =>
    obtain ⟨n,f⟩ := r.level
    exact starts_L (f n le_rfl)
  | full | roots => exact ⟨_,rfl⟩
  | bank | face => omega
  | child _ _ i _ | save _ _ i _ | localW _ _ _ _ i | script _ _ _ i | short _ _ _ _ _ i =>
    obtain ⟨T,rfl⟩ := i eq
    exact ⟨_,rfl⟩

theorem Source.no_full_cut (a : Source U h b Z)
    (r : Restored Z (b+4) (recallOutput Z b m) A) (j : ℕ) (le : j≤b+4) :
    ∀ t g, ¬Shape t g j j (A.drop (j-1)) := by
  by_cases early : j≤b
  · exact fun t g=>a.no_earlier_shape r j early t g j
  have f : Frames.Ready U h b mixed 1 := a.1.ready
  have ad := f.addr
  obtain ⟨T,e⟩ := a.path.1.pre.trans r.1.pre
  have eq : A=U++[pt h b,face h b (b+1),row h b (b+1) (b+2) .root,
      row h b (b+1) (b+3) (.ptr 3),face h b (b+4)]++T := by
    rw [←e];simp [beforeRow,cell,rows,List.append_assoc]
  intro t g z
  obtain ⟨F,u⟩ := z.leading rfl
  rw [eq,List.append_assoc,show j-1=U.length+(j-b) by omega,←List.drop_drop,List.drop_left] at u
  have alt : j-b=1 ∨ j-b=2 ∨ j-b=3 ∨ j-b=4 := by omega
  have hh := f.low
  rcases alt with x|x|x|x <;> simp [x,face,row,pt] at u
  omega
#print axioms first_read
#print axioms force_read
#print axioms forced_exposure
#print axioms stem_cofinal
#print axioms four_cofinal
#print axioms cofinal_bo
#print axioms cofinal_exists
#print axioms LowSix.append
#print axioms low_arg
#print axioms low_panel
#print axioms low_full
#print axioms low_tree
#print axioms Shape.low
#print axioms Source.no_earlier_shape
#print axioms Shape.leading
#print axioms Source.no_full_cut
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
