import LogicUnity.Lanes.AstraA8.Six

/-! Operators on ranked continuations. The request relation has only
positive premises. It tests actual external exits and requests a single
copy or a single additional block of a limit child. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

structure Op where
  H : Pat
  K : Pat
  S : ℕ → Prop
  f : ℕ → ℕ
  accept : Pat → Prop

def Op.out (o : Op) (V : Pat) := o.K ++ V.map (mapRow o.f)

structure Test (o : Op) (V : Pat) : Prop where
  ren : Ren o.H.length o.K.length o.S o.f
  left : base<+:o.H
  right : base<+:o.K
  start : A o.K
  allowed : o.accept V
  supported : OnRows o.S V
  valid : Valid (o.H++V)
  clean : Clean (o.H++V)
  ranked : A (o.H++V)
  target : Valid (o.out V)
  pure : Clean (o.out V)

def Red (o : Op) := ∀ V, Test o V → A (o.out V)

def Link (o : Op) (V : Pat) (t : R) (W : Pat) (q : R) :=
  t∈V ∧ src t≤o.H.length ∧ ∃ B u,
    src u=src t ∧ hd u=hd t ∧ stamp u=stamp t ∧ OnRows o.S (B++[u]) ∧
    RawLiteralReach.Reaches (o.H++V) (o.H++B++[u]) ∧
    Valid (o.H++B++[u]) ∧ Clean (o.H++B++[u]) ∧ A (o.H++B++[u]) ∧
    W=o.out B ∧ q=mapRow o.f u ∧
    src q=o.f (src t) ∧ hd q=o.f (hd t) ∧
    Valid W ∧ Valid (W++[q]) ∧ Clean (W++[q]) ∧
    Below (o.out V) (W++[q]) ∧ A W

variable {o a : Op} {H K B V Z W P Q : Pat} {q t : R} {p : ℕ}

/-- The support may be narrowed for a repeated block. -/
def copyOp (W : Pat) (q : R) : Op :=
  ⟨W.take (cutLo q-1), W, Dom q, act q, fun V=>V=spanRows W q⟩

def repOp (H B : Pat) (S : ℕ→Prop) (k : ℕ) : Op :=
  ⟨H, H++RawTransientClosure.copies (H.length+1) B k, S,
    sh (H.length+1) (B.length*k), fun V=>V=B⟩

inductive Part (W : Pat) (q : R) : Op → Prop
  | copy (h : 3≤hd q) : Part W q (copyOp W q)
  | rep {p i j k : ℕ} {S : ℕ→Prop} (lo : 3≤p) (eq : q=([0,1,2,p,i,j],3)) :
      Part W q (repOp (W.take (p-1)) (W.drop (p-1)) S k)

def Request (a o : Op) :=
  ∃ V t W q X, Test o V ∧ Link o V t W q ∧ Part W q a ∧
    StepR rawStep X (W++[q]) ∧ ∀ U, Test a U → a.out U <+: X

theorem test_exit {D : Pat→Prop} (cl : Closed D) (v : Test o V) (d : D (o.out V))
    (no : ¬A (o.out V)) :
    ∃ t W q, Link o V t W q ∧ D (W++[q]) ∧ ¬A (W++[q]) := by
  by_contra none
  apply no
  apply attach_exact (E:=fun p b sig=>∃ t∈V,src t≤o.H.length ∧
    src t=p ∧ hd t=b ∧ stamp t=sig) cl v.ren v.left v.right v.start _ v.valid v.clean
    v.ranked ⟨v.supported,fun t m l=>⟨t,m,l,rfl,rfl,rfl⟩⟩ v.target v.pure d
  rintro _ _ _ ⟨t,m,l,rfl,rfl,rfl⟩
    ⟨B,u,s,h,g,sup,r,vx,cx,ax,se,he,vw,vy,cy,dy,below,aw,bad⟩
  exact none ⟨t,_,_,⟨m,l,B,u,s,h,g,sup,r,vx,cx,ax,rfl,rfl,se,he,vw,vy,cy,below,aw⟩,dy,bad⟩

theorem copy_test (vw : Valid W) (v : Valid (W++[q])) (c : Clean (W++[q])) (a : A W)
    (h : 3≤hd q) (fit : Fits q (spanRows W q)) :
    Test (copyOp W q) (spanRows W q) ∧
    StepR rawStep ((copyOp W q).out (spanRows W q)) (W++[q]) := by
  have u := rowAt_last v
  have l : 3≤cutLo q := h.trans (head_le_cut u.increasing u.step_fits)
  have b := cuts u
  let H := W.take (cutLo q-1)
  have bh : base<+:H := List.prefix_of_prefix_length_le vw.starts
    (List.take_prefix ..) (by rw [List.length_take]; change 2≤_; omega)
  have len : H.length=cutLo q-1 := by rw [List.length_take]; omega
  have pre : H++spanRows W q<+:W := by unfold H spanRows;rw [←List.take_add];exact List.take_prefix ..
  have srcbase := bh.trans (List.prefix_append H (spanRows W q))
  have cw := clean_pre c (List.prefix_append W [q])
  have F : Ren H.length W.length (Dom q) (act q) := by rw [len]; exact act_ren u h
  have go : StepR rawStep ((copyOp W q).out (spanRows W q)) (W++[q]) :=
    ⟨0,by simp only [rawStep,high_case v h fit,if_pos,m_run v cw h fit]; rfl⟩
  exact ⟨⟨F,bh,vw.starts,a,rfl,fit.dom,vw.prefix srcbase pre,clean_pre cw pre,
    acc_pre vw cw a srcbase pre,raw_call_valid v go.choose_spec,clean_copied v cw h fit⟩,go⟩

def Blocks (H B : Pat) (k : ℕ) := H++RawTransientClosure.copies (H.length+1) B k

theorem rep_out {S : ℕ→Prop} {k : ℕ} :
    (repOp H B S k).out B = Blocks H B (k+1) := List.append_assoc ..

theorem rep_first : Blocks H B 1=H++B := by
  have e : sh (H.length+1) 0=id := by funext x; simp [sh]
  have mid : mapRow id=id := by funext x; simp [mapRow]
  simp [Blocks,RawTransientClosure.copies,e,mid]

theorem rep_test {S : ℕ→Prop} {k : ℕ} (b : base<+:H)
    (v : Valid (H++B)) (c : Clean (H++B)) (a : A (H++B))
    (s : OnRows S B) (sm : ∀ x,x≤2→S x) (hi : ∀ x,H.length<x→S x)
    (ak : A (Blocks H B k)) (w : Valid (Blocks H B (k+1))) :
    Test (repOp H B S k) B := by
  have lo : 3≤H.length+1 := Nat.succ_le_succ b.length_le
  have fr : Ren H.length (Blocks H B k).length S (sh (H.length+1) (B.length*k)) := by
    simp only [Blocks,List.length_append,RawTransientClosure.copies_len]
    have F := shift_ren lo (B.length*k)
    exact ⟨b.length_le,by omega,sm,F.fix,hi,F.shift,fun _ _=>F.lt trivial trivial⟩
  refine ⟨fr,b,b.trans (List.prefix_append ..),ak,rfl,s,v,c,a,?_,?_⟩
  · rwa [rep_out]
  · rw [rep_out]; exact clean_blocks c v lo rfl _

/-- Locate an actual failed attachment in the repeat, with at least one
whole old block before it. -/
theorem rep_split {S : ℕ→Prop} {k : ℕ} (b : base<+:H)
    (v : Valid (H++B)) (c : Clean (H++B)) (a : A (H++B))
    (s : OnRows S B) (sm : ∀ x,x≤2→S x) (hi : ∀ x,H.length<x→S x)
    (w : Valid (Blocks H B k)) (no : ¬A (Blocks H B k)) :
    ∃ j, 1≤j ∧ Test (repOp H B S j) B ∧ (repOp H B S j).out B <+: Blocks H B k ∧
      ¬A ((repOp H B S j).out B) := by
  induction k with
  | zero =>
    have ah := acc_pre v c a b (List.prefix_append ..)
    exact (no (by simpa [Blocks,RawTransientClosure.copies] using ah)).elim
  | succ k ih =>
    have pre : Blocks H B k <+: Blocks H B (k+1) := by
      rw [←rep_out (S:=S)]; exact List.prefix_append ..
    by_cases yes : A (Blocks H B k)
    · have pos : 1≤k := by
        cases k with
        | zero => rw [rep_first] at no; contradiction
        | succ => omega
      exact ⟨k,pos,rep_test b v c a s sm hi yes w,by rw [rep_out],by rwa [rep_out]⟩
    obtain ⟨j,l,t,p,f⟩ := ih (w.prefix (b.trans (List.prefix_append ..)) pre) yes
    exact ⟨j,l,t,p.trans pre,f⟩

theorem limit_split {S : ℕ→Prop} {i j : ℕ} (lo : 3≤p)
    (vw : Valid W) (v : Valid (W++[([0,1,2,p,i,j],3)]))
    (c : Clean W) (a : A W) (no : ¬A (W++[([0,1,2,p,i,j],3)]))
    (s : OnRows S (W.drop (p-1))) (sm : ∀ x,x≤2→S x) (hi : ∀ x,p≤x→S x) :
    ∃ k X, 1≤k ∧ StepR rawStep X (W++[([0,1,2,p,i,j],3)]) ∧
      let o := repOp (W.take (p-1)) (W.drop (p-1)) S k
      Test o (W.drop (p-1)) ∧ o.out (W.drop (p-1)) <+: X ∧ ¬A (o.out (W.drop (p-1))) := by
  by_contra none
  apply no
  refine Acc.intro _ ?_
  rintro X ⟨k,hk⟩
  obtain ⟨le,go⟩ := node_run lo v k
  rw [go] at hk
  cases hk
  have b : base<+:W.take (p-1) := List.prefix_of_prefix_length_le vw.starts
    (List.take_prefix ..) (by rw [List.length_take]; change 2≤_; omega)
  have len : (W.take (p-1)).length+1=p := by rw [List.length_take];omega
  by_contra bad
  obtain ⟨j,pos,t,pre,f⟩ := rep_split (k:=2^(k+1)) b (by rwa [List.take_append_drop])
    (by rwa [List.take_append_drop]) (by rwa [List.take_append_drop]) s sm
    (fun _ l=>hi _ (by omega)) (by unfold Blocks;rw [len];exact raw_call_valid v go)
    (by unfold Blocks;rwa [len])
  unfold Blocks at pre
  rw [len] at pre
  exact none ⟨j,_,pos,⟨k,go⟩,t,pre,f⟩

theorem request_failure (v : Test o V) (no : ¬A (o.out V)) :
    ∃ a, Request a o ∧ ¬Red a := by
  obtain ⟨t,W,q,link,_,fail⟩ := test_exit (D:=fun _=>True)
    ⟨fun _ _ _=>trivial,fun _ _=>trivial⟩ v trivial no
  have l := link
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,vw,w,c,_,aw⟩ := l
  have nic := c q (by simp) (by rw [(rowAt_last w).own];have := vw.base_len;omega)
  rcases nic with ⟨i,j,rfl⟩|⟨p,i,j,lo,rfl⟩|⟨hi,_⟩
  · exact (no_base_exit (D:=fun _=>True) (p:=2) le_rfl
      ⟨W,_,vw,w,c,trivial,aw,fail,rfl,rfl⟩).elim
  · obtain ⟨k,X,_,go,tk,pre,f⟩ := limit_split (S:=fun _=>True) lo vw w
      (clean_pre c (List.prefix_append ..)) aw fail (fun _ _ _ _=>trivial) (by intros;trivial) (by intros;trivial)
    refine ⟨_,⟨V,t,W,_,X,v,link,.rep (k:=k) (S:=fun _=>True) lo rfl,go,?_⟩,fun red=>f (red _ tk)⟩
    intro U test
    have : U=W.drop (p-1) := test.allowed
    rwa [this]
  obtain ⟨test,go⟩ := copy_test vw w c aw hi (bad_fit w vw aw fail hi)
  refine ⟨_,⟨V,t,W,q,_,v,link,.copy hi,go,?_⟩,?_⟩
  · intro U g
    have : U=spanRows W q := g.allowed
    rw [this]
  · intro red
    apply fail
    have fit := bad_fit w vw aw fail hi
    refine Acc.intro _ ?_
    rintro X ⟨i,r⟩
    rw [step_M (high_case w hi fit) (m_run w (clean_pre c (List.prefix_append ..)) hi fit) r]
    exact red _ test

theorem reducible (acc : Acc Request o) : Red o := by
  induction acc with
  | intro o _ ih =>
    intro V v
    by_contra fail
    obtain ⟨a,r,no⟩ := request_failure v fail
    exact no (ih a r)

theorem below_rank (v : Valid P) (c : Clean P) (a : A P) (b : Below P Q) :
    Valid Q ∧ Clean Q ∧ A Q ∧ ReflTransGen (StepR rawStep) Q P := by
  induction b with
  | self => exact ⟨v,c,a,.refl⟩
  | @pre X Y _ pre baseY ih =>
    obtain ⟨vx,cx,ax,path⟩ := ih
    refine ⟨vx.prefix baseY pre,clean_pre cx pre,acc_pre vx cx ax baseY pre,?_⟩
    rcases pre.length_le.eq_or_lt with eq|lt
    · obtain ⟨T,rfl⟩ := pre
      simp at eq
      simpa [eq] using path
    exact (earlier vx cx ax baseY pre lt).to_reflTransGen.trans path
  | step _ go ih =>
    obtain ⟨vx,cx,ax,path⟩ := ih
    exact ⟨raw_call_valid vx go.choose_spec,clean_step vx cx go,ax.inv go,.head go path⟩

theorem request_bound (edge : Request a o) (red : Red o) :
    ∃ V, Test o V ∧ ∀ U, Test a U → TransGen (StepR rawStep) (a.out U) (o.out V) := by
  obtain ⟨V,t,W,q,X,v,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,down,_⟩,_,go,pre⟩ := edge
  obtain ⟨w,c,aw,path⟩ := below_rank v.target v.pure (red _ v) down
  have vx := raw_call_valid w go.choose_spec
  have cx := clean_step w c go
  refine ⟨V,v,fun U u=>?_⟩
  have pth := (below_rank vx cx (aw.inv go) (.pre .self (pre U u) u.target.starts)).2.2.2
  have mid : TransGen (StepR rawStep) (a.out U) (W++[q]) := by
    rcases reflTransGen_iff_eq_or_transGen.mp pth with e|l
    · exact .single (e ▸ go)
    · exact .tail l go
  rcases reflTransGen_iff_eq_or_transGen.mp path with e|l
  · rwa [e]
  exact mid.trans l

theorem accessible (red : Red o) : Acc Request o := by
  have aux : ∀ X, Acc (TransGen (StepR rawStep)) X → ∀ a : Op,
      (∀ U, Test a U → TransGen (StepR rawStep) (a.out U) X) → Acc Request a := by
    intro X h
    induction h with
    | intro X ax ih =>
      intro b lt
      have rb : Red b := fun U t=>acc_transGen_iff.mp (ax _ (lt U t))
      refine Acc.intro _ ?_
      intro a edge
      obtain ⟨V,v,l⟩ := request_bound edge rb
      exact ih _ (lt V v) a l
  refine Acc.intro _ ?_
  intro a edge
  obtain ⟨V,v,l⟩ := request_bound edge red
  exact aux _ (acc_transGen_iff.mpr (red _ v)) a l

theorem red_iff : Red o ↔ Acc Request o := ⟨accessible,reducible⟩

#print axioms test_exit
#print axioms copy_test
#print axioms limit_split
#print axioms request_failure
#print axioms red_iff
end LogicUnity.Lanes.AstraA8.Transform
