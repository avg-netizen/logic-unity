import LogicUnity.Lanes.AstraA8.Operators

/-! A linked failure in a repeated suffix. The support of the repetition
is part of the operator, even when the terminal was a triple. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {W Z T V H B : Pat} {r q t y : R} {c p i : ℕ} {o : Op}

structure Failure (W : Pat) (q : R) : Prop where
  pre : Valid W
  six : Six (W++[q])
  start : A W
  fail : ¬A (W++[q])

theorem Failure.bad (f : Failure W q) : Bad Six (src q) (hd q) :=
  ⟨_,_,f.pre,f.six.1,f.six.2.1,f.six,f.start,f.fail,rfl,rfl⟩

theorem Failure.nice (f : Failure W q) : Nice q :=
  f.six.2.1 q (by simp) (by rw [(rowAt_last f.six.1).own];have := f.pre.base_len;omega)

theorem Failure.copy (f : Failure W q) (hi : 3≤hd q) :
    let a := copyOp W q
    Test a (spanRows W q) ∧ Six (a.out (spanRows W q)) ∧ ¬A (a.out (spanRows W q)) := by
  have fit := bad_fit f.six.1 f.pre f.start f.fail hi
  obtain ⟨test,go⟩ := copy_test f.pre f.six.1 f.six.2.1 f.start hi fit
  refine ⟨test,six_step f.six go,?_⟩
  intro yes
  apply f.fail
  refine Acc.intro _ ?_
  rintro X ⟨k,hk⟩
  rw [step_M (high_case f.six.1 hi fit)
    (m_run f.six.1 (clean_pre f.six.2.1 (List.prefix_append ..)) hi fit) hk]
  exact yes

theorem failed_link (v : Test o V) (d : Six (o.out V)) (no : ¬A (o.out V)) :
    ∃ t W q, Link o V t W q ∧ Failure W q := by
  obtain ⟨t,W,q,l,s,b⟩ := test_exit six_closed v d no
  refine ⟨t,W,q,l,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,vw,_,_,_,aw⟩ := l
  exact ⟨vw,s,aw,b⟩

theorem Link.data (l : Link o V t W q) :
    o.K<+:W ∧ src q=o.f (src t) ∧ hd q=o.f (hd t) ∧ q.1.length=t.1.length := by
  obtain ⟨_,_,B,u,_,_,sig,_,_,_,_,_,rfl,rfl,se,he,_⟩ := l
  exact ⟨List.prefix_append ..,se,he,(List.length_map _).trans (congrArg Prod.fst sig)⟩

theorem head_cut_short (u : RowAt i q) (e : hd q=cutLo q) : q.1.length=3 := by
  have sz := u.nontrivial
  have st := u.step
  have fit := u.step_fits
  unfold StepAllowed at st
  by_contra ne
  have pos : 0<q.1.length-(q.2+2) := by omega
  have lt := List.pairwise_iff_getElem.mp u.increasing 0 (q.1.length-(q.2+2))
    (by omega) (by omega) pos
  rw [hd,head_getD,cutLo,fromEnd,List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by omega)] at e
  exact lt.ne e

def band (c p x : ℕ) := x≤c ∨ p≤x

def repeatAt (W : Pat) (c p k : ℕ) :=
  repOp (W.take (p-1)) (W.drop (p-1)) (band c p) k

theorem repeat_pre {k : ℕ} (pos : 1≤k) : W<+:(repeatAt W c p k).K := by
  let L := W.take (p-1)
  let U := W.drop (p-1)
  change W<+:Blocks L U k
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [rep_first,List.take_append_drop]
    | succ k =>
      rw [←rep_out (S:=band c p)]
      exact (ih (by omega)).trans (List.prefix_append ..)

theorem triple_output (v : Valid (W++[q])) (h : 3≤hd q) (e : hd q=cutLo q) :
    (copyOp W q).out (spanRows W q) = (repeatAt W c (cutLo q) 1).out (W.drop (cutLo q-1)) := by
  have u := rowAt_last v
  have b := cuts u
  have l : 3≤cutLo q := by omega
  have len : (W.take (cutLo q-1)).length+1=cutLo q := by rw [List.length_take];omega
  have eq : act q=sh (cutLo q) ((W.drop (cutLo q-1)).length*1) := by
    funext x
    by_cases lt : x<cutLo q
    · rw [sh,if_pos lt]
      apply act_eq u
      unfold apEntry
      erw [if_neg (show ¬cutHi q<x by omega),if_pos (show x<hd q by omega)]
    rw [sh,if_neg lt,act,if_neg lt,u.own,List.length_drop];omega
  have same : (repeatAt W c (cutLo q) 1).K=W :=
    (rep_first (H:=W.take (cutLo q-1)) (B:=W.drop (cutLo q-1))).trans (List.take_append_drop ..)
  rw [Op.out,Op.out,same,Five.short_span v (by rw [head_cut_short u e];decide) (by omega)]
  change W++(W.drop (cutLo q-1)).map (mapRow (act q)) = W++(W.drop (cutLo q-1)).map (mapRow (sh ((W.take (cutLo q-1)).length+1) ((W.drop (cutLo q-1)).length*1)))
  rw [len,←eq]

def Echo (W : Pat) (c p : ℕ) (y : R) (T : Pat) (r : R) :=
  ∃ k, 1≤k ∧ Test (repeatAt W c p k) (W.drop (p-1)) ∧
    Link (repeatAt W c p k) (W.drop (p-1)) y T r

theorem echo_of_failure (f : Failure W q) (lo : 3≤c) (cp : c<p)
    (clear : ClearAt c p W) (se : src q=p) (kind : hd q=p ∨ hd q<3) :
    ∃ y T r, Echo W c p y T r ∧ Failure T r := by
  have sm : ∀ x,x≤2→band c p x := fun _ _=>.inl (by omega)
  have hi : ∀ x,p≤x→band c p x := fun _ u=>.inr u
  have cw := clean_pre f.six.2.1 (List.prefix_append W [q])
  suffices ∃ k, 1≤k ∧ Test (repeatAt W c p k) (W.drop (p-1)) ∧
      Six ((repeatAt W c p k).out (W.drop (p-1))) ∧ ¬A ((repeatAt W c p k).out (W.drop (p-1))) by
    obtain ⟨k,pos,test,d,n⟩ := this
    obtain ⟨y,T,r,l,bad⟩ := failed_link test d n
    exact ⟨y,T,r,⟨k,pos,test,l⟩,bad⟩
  rcases f.nice with ⟨i,j,rfl⟩|⟨p',i,j,_,rfl⟩|⟨hq,_⟩
  · change 2=p at se;omega
  · change p'=p at se; subst p'
    obtain ⟨k,X,pos,go,test,pre,fail⟩ := limit_split (by omega) f.pre f.six.1 cw f.start
      f.fail clear sm hi
    exact ⟨k,pos,test,six_closed.pre (six_step f.six go) pre test.target.starts,fail⟩
  rw [src,if_neg (by omega)] at se
  have eq : hd q=cutLo q := by omega
  obtain ⟨_,d,no⟩ := f.copy hq
  rw [triple_output (c:=c) f.six.1 hq eq,se] at d no
  refine ⟨1,le_rfl,?_,d,no⟩
  have b := cuts (rowAt_last f.six.1)
  have baseH : base<+:W.take (p-1) := List.prefix_of_prefix_length_le f.pre.starts
    (List.take_prefix ..) (by rw [List.length_take]; change 2≤_;omega)
  apply rep_test baseH (by rw [List.take_append_drop];exact f.pre) (by rwa [List.take_append_drop])
    (by rw [List.take_append_drop];exact f.start) clear sm
    (fun x hx=>hi x (by rw [List.length_take] at hx;omega))
  · rw [rep_first,List.take_append_drop];exact f.start
  · rw [←rep_out (S:=band c p)];exact d.1

def Earlier (c : ℕ) := ∀ x,x<c→∀ b,¬Bad Six x b

theorem Failure.wide (f : Failure T r) (small : Earlier (src r)) :
    3≤hd r ∧ hd r<src r ∧ r.1.length=6 := by
  have u := rowAt_last f.six.1
  have sp : 3≤src r := by
    by_contra! l;exact no_base_exit (by omega : src r≤2) f.bad
  have same : ∀ x,x<src r→∀ b,¬Bad Six x b := small
  have safe : ∀ t∈T.drop (src r-1),src t<src r→¬Bad Six (src t) (hd t) :=
    fun _ _ l=>same _ l _
  have other : hd r≠src r ∧ 3≤hd r := by
    by_contra! n
    apply f.fail
    exact relay (Z:=T) six_closed (c:=src r-1) (by omega)
      (fun x l=>same _ (by omega)) _ T r (List.prefix_refl _)
      (fun _ _ x _=>by omega) f.pre f.six.1 f.six.2.1 f.six f.start rfl rfl safe (.inr (by omega))
  have eq : src r=cutLo r := if_neg (by omega)
  have lt : hd r<src r := lt_of_le_of_ne (hd_src u) other.1
  refine ⟨other.2,lt,?_⟩
  have len := f.six.2.2 r (by simp)
  have mn := u.nontrivial
  by_contra ne
  have four : r.1.length=4 := by
    have ns : suitable r.1=false := by
      rcases f.nice with ⟨_,_,e⟩|⟨_,_,_,_,e⟩|high
      · rw [e] at other;change _ ∧ 3≤0 at other;omega
      · rw [e] at other;change _ ∧ 3≤0 at other;omega
      exact high.2
    by_cases tri : r.1.length=3
    · have step := Five.short_step u (by omega)
      rw [eq,hd,head_getD,cutLo,step,fromEnd,tri] at lt
      exact (lt_irrefl _ lt).elim
    by_contra! n
    simp [suitable,show r.1.length=5 by omega] at ns
  have clear := pair_clear f.six.1 f.pre f.start f.fail other.2 four
  rw [←eq] at clear
  exact f.fail (relay (Z:=T) six_closed lt (fun x l=>same _ (by omega)) _ T r
    (List.prefix_refl _) clear f.pre f.six.1 f.six.2.1 f.six f.start rfl rfl safe
    (.inl ⟨rfl,four.le⟩))

theorem Echo.data (v : Valid W) (lo : 3≤c) (cp : c<p) (bound : p≤W.length)
    (clear : ClearAt c p W) (e : Echo W c p y T r) :
    W<+:T ∧ y∈W.drop (p-1) ∧ src y≤c ∧ src r=src y ∧ hd r=hd y ∧
    r.1.length=y.1.length ∧ (∀ x∈r.1,c<x → W.length<x) := by
  obtain ⟨k,pos,test,l⟩ := e
  obtain ⟨pre,se,he,sz⟩ := l.data
  obtain ⟨my,ly,B,u,_,_,_,sup,_,_,_,_,_,rfl,_⟩ := l
  have init := repeat_pre (W:=W) (c:=c) (p:=p) pos
  have le := init.length_le
  let a := repeatAt W c p k
  have len : a.H.length+1=p := by
    change (W.take (p-1)).length+1=p
    rw [List.length_take];omega
  obtain ⟨i,uy⟩ := row_mem v (List.mem_of_mem_drop my)
  have hh := hd_src uy
  change src y≤a.H.length at ly
  have low : src y≤c := (clear _ my _ (src_mem uy)).resolve_right (by omega)
  have fix (x : ℕ) (lx : x≤c) : a.f x=x :=
    if_pos (show x<a.H.length+1 by omega)
  refine ⟨init.trans pre,my,low,se.trans (fix _ low),he.trans (fix _ (by omega)),sz,?_⟩
  intro x mx gt
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
  have s : band c p z := sup u (by simp) _ mz
  change c<a.f z at gt
  change W.length<a.f z
  rcases s with small|big
  · rw [fix _ small] at gt;omega
  rw [test.ren.shift _ (show a.H.length<z by omega)]
  change W.length≤a.K.length at le
  change W.length<z+(a.K.length-a.H.length)
  omega

theorem Echo.reaches (v : Valid W) (lo : 3≤c) (cp : c<p) (bound : p≤W.length)
    (clear : ClearAt c p W) (e : Echo W c p y T r) (bad : Failure T r) (early : Earlier c) :
    src y=c ∧ src r=c ∧ hd r=hd y ∧ y.1.length=6 ∧ r.1.length=6 ∧
    3≤hd r ∧ hd r<c ∧ W.length<cutHi r ∧ W.drop (c-1)<+:spanRows T r ∧
    p≤fromEnd y.1 2 ∧ fromEnd y.1 2<cutHi r ∧ y∈spanRows T r := by
  obtain ⟨pre,m,low,se,he,sz,gap⟩ := e.data v lo cp bound clear
  have eq : src r=c := by
    by_contra! ne
    exact early _ (by omega) _ bad.bad
  obtain ⟨hi,lt,len⟩ := bad.wide (by rwa [eq])
  have sr : cutLo r=c := by rwa [src,if_neg (by omega)] at eq
  have u := rowAt_last bad.six.1
  have b := cuts u
  have gt := gap (cutHi r) (end_mem (by omega) (by have := u.step_fits;omega)) (by omega)
  have sub : W.drop (c-1)<+:spanRows T r := by
    obtain ⟨B,rfl⟩ := pre
    rw [spanRows,sr,List.drop_append_of_le_length (by omega)]
    apply List.prefix_of_prefix_length_le (List.prefix_append ..) (List.take_prefix ..)
    simp only [List.length_take,List.length_append,List.length_drop];omega
  have pos := Five.drop_addr v m
  have cap := (Five.addr v (List.mem_of_mem_drop m)).2.1
  exact ⟨by omega,eq,he,by omega,len,hi,by omega,gt,sub,pos,by omega,
    sub.subset (Five.in_drop v (List.mem_of_mem_drop m) (by omega))⟩

#print axioms echo_of_failure
#print axioms Failure.wide
#print axioms Echo.reaches
end LogicUnity.Lanes.AstraA8.Transform
