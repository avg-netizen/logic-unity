import LogicUnity.Lanes.AstraA8.Active

/-! Closure on a family of operators admitting late pairs, limits and
triples. Tests may have arbitrary internal calls and arbitrary arity
six in the target history. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {a o : Op} {W Z V : Pat} {t q : R} {c p : ℕ}

def WideAt (c : ℕ) (y : R) := src y=c ∧ 3≤hd y ∧ hd y<c ∧ y.1.length=6

theorem narrow_back (f : Failure W q) (lo : 3≤c) (cp : c<p) (bound : p≤W.length)
    (early : Earlier c) (clear : ClearAt c p W) (eq : src q=p) (cap : hd q≤c ∨ hd q=p)
    (narrow : hd q<3 ∨ q.1.length≤4) :
    ∃ y∈W.drop (p-1), WideAt c y ∧ Bad Six c (hd y) := by
  by_cases simple : hd q=p ∨ hd q<3
  · obtain ⟨y,T,r,e,g⟩ := echo_of_failure f lo cp clear eq simple
    obtain ⟨_,m,_⟩ := e.data f.pre lo cp bound clear
    obtain ⟨sy,sr,h,sz,_,hi,l,_⟩ := e.reaches f.pre lo cp bound clear g early
    have b := g.bad
    rw [sr,h] at b
    exact ⟨y,m,⟨sy,by omega,by omega,sz⟩,b⟩
  have hi : 3≤hd q := by omega
  have len : q.1.length=4 := by
    have u := rowAt_last f.six.1
    have mn := u.nontrivial
    by_contra! n
    have tri : q.1.length=3 := by omega
    rw [src,if_neg (by omega),cutLo,Five.short_step u (by omega),fromEnd,tri] at eq
    have h : hd q=p := by rwa [hd,head_getD]
    omega
  rcases (show hd q≤c by omega).eq_or_lt with he|lt
  · obtain ⟨y,T,r,ret,g⟩ := pair_lift (Z:=W) f lo cp he eq len early (fun _ m _ _=>m)
    obtain ⟨_,_,_,_,_,_,_,m,sy,sr,h,sz,_,hy,l,_⟩ := ret
    have b := g.bad
    rw [sr,h] at b
    exact ⟨y,m,⟨sy,by omega,by omega,sz⟩,b⟩
  have st := eq
  rw [src,if_neg (by omega)] at st
  have gap := pair_clear f.six.1 f.pre f.start f.fail hi len
  rw [st] at gap
  exfalso
  apply f.fail
  apply relay (Z:=W) six_closed (show hd q<p by omega) (fun _ l=>early _ (by omega)) _ W q
    (List.prefix_refl _) gap f.pre f.six.1 f.six.2.1 f.six f.start eq rfl _ (.inl ⟨rfl,len.le⟩)
  intro y my sy
  obtain ⟨_,uy⟩ := row_mem f.pre (List.mem_of_mem_drop my)
  have := gap _ my _ (src_mem uy)
  exact early _ (by omega) _

/-- The test on lower images can be discharged by cost minimality.
An operator can also omit those images altogether. -/
structure Gate (o : Op) (c p : ℕ) : Prop where
  base : 3≤c
  gap : c<p
  bound : p≤o.K.length
  early : Earlier c
  external : ∀ x, o.S x → x≤o.H.length → o.f x≤c ∨ o.f x=p
  cheap : ∀ x z, o.S x → o.S z → z≤x → o.f x=c → ¬Bad Six c (o.f z)
  clear : ClearAt c p o.K
  old : ∀ y∈o.K.drop (p-1), WideAt c y → ¬Bad Six c (hd y)
  width : ∀ V, Test o V → Width (o.out V)

theorem Gate.link (g : Gate o c p) (v : Test o V) (l : Link o V t W q) (bad : Failure W q) :
    src q=p ∧ 3≤hd q ∧ q.1.length=6 := by
  obtain ⟨pre,se,he,_⟩ := l.data
  obtain ⟨m,ext,B,u,_,_,_,sup,_,vx,_,_,rfl,_,_⟩ := l
  have F := v.ren
  obtain ⟨_,ut⟩ := row_mem v.valid (List.mem_append_right _ m)
  have ds := v.supported _ m _ (src_mem ut)
  have dh := v.supported _ m _ (head_mem ut)
  have le := hd_src ut
  have sp : src q=p := by
    rcases g.external _ ds ext with low|late
    · have b := bad.bad
      rw [se,he] at b
      rcases low.eq_or_lt with eq|lt
      · rw [eq] at b
        exact (g.cheap _ _ ds dh le eq b).elim
      exact (g.early _ lt _ b).elim
    exact se.trans late
  have cap : hd q≤c ∨ hd q=p := by rw [he];exact g.external _ dh (le.trans ext)
  have bound := g.bound
  have clear : ClearAt c p (o.out B) := by
    unfold ClearAt Op.out
    rw [List.drop_append_of_le_length (by omega)]
    intro y my x mx
    rcases List.mem_append.mp my with old|new
    · exact g.clear _ old _ mx
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp new
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mx
    by_cases low : w≤o.H.length
    · have := g.external w (sup z (by simp [mz]) w mw) low
      omega
    rw [F.shift w (by omega)]
    right;omega
  have wide : ¬(hd q<3 ∨ q.1.length≤4) := by
    intro n
    obtain ⟨y,my,⟨sy,_,_,_⟩,b⟩ := narrow_back bad g.base g.gap
      (bound.trans pre.length_le) g.early clear sp cap n
    unfold Op.out at my
    rw [List.drop_append_of_le_length (by omega)] at my
    rcases List.mem_append.mp my with old|new
    · exact g.old _ old ⟨sy,by assumption,by assumption,by assumption⟩ b
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp new
    obtain ⟨_,uz⟩ := row_mem vx (List.mem_append_left _ (List.mem_append_right _ mz))
    have d := sup z (List.mem_append_left _ mz)
    have h := d _ (head_mem uz)
    rw [F.src z h] at sy
    rw [F.head] at b
    exact g.cheap _ _ (d _ (src_mem uz)) h (hd_src uz) sy b
  have hi : 3≤hd q := by omega
  have ns : suitable q.1=false := by
    rcases bad.nice with ⟨_,_,e⟩|⟨_,_,_,_,e⟩|x
    · rw [e] at hi; contradiction
    · rw [e] at hi; contradiction
    exact x.2
  have size := bad.six.2.2 q (by simp)
  refine ⟨sp,hi,?_⟩
  by_contra! n
  simp [suitable,show q.1.length=5 by omega] at ns

theorem Gate.close (g : Gate o c p)
    (wide : ∀ V t W q, Test o V → Link o V t W q → src q=p → 3≤hd q → q.1.length=6 →
      Acc JumpRequest (copyOp W q)) : Acc JumpRequest o := by
  apply jump_iff.mp
  intro V v
  by_contra no
  obtain ⟨t,W,q,l,f⟩ := failed_link v ⟨v.target,v.pure,g.width V v⟩ no
  obtain ⟨sp,hi,sz⟩ := g.link v l f
  obtain ⟨test,_,fail⟩ := f.copy hi
  exact fail (jump_red (wide V t W q v l sp hi sz) _ test)

theorem Gate.short (g : Gate o c p)
    (short : ∀ V, Test o V → ∀ t∈V,src t≤o.H.length → o.f (src t)=p →
      hd t<3 ∨ t.1.length≤4) : Acc JumpRequest o := by
  apply g.close
  intro V t W q v l sp hi sz
  obtain ⟨_,se,he,len⟩ := l.data
  rcases short V v t l.1 l.2.1 (se.symm.trans sp) with low|small
  · rw [v.ren.fix _ (by omega)] at he;omega
  omega

theorem earlier_four : Earlier 4 := by
  rintro x l b ⟨W,q,v,w,g,d,a,n,rfl,rfl⟩
  have f : Failure W q := ⟨v,d,a,n⟩
  obtain ⟨hi,lt,_⟩ := f.wide (fun _ m _=>no_base_exit (by omega))
  omega

theorem cheap_four {b : ℕ} (low : b<3 ∨ b=4) : ¬Bad Six 4 b := by
  rintro ⟨W,q,v,w,g,d,a,n,eq,rfl⟩
  have f : Failure W q := ⟨v,d,a,n⟩
  obtain ⟨hi,lt,_⟩ := f.wide (by rw [eq];exact earlier_four)
  omega

/-- Simultaneously move 3 to 4 and 4 to any p above 4. The old suffix
may contain exits through 4, including pairs, triples and limits. -/
theorem move_four (n : o.H.length=4) (f3 : o.f 3=4) (f4 : o.f 4=p)
    (gap : 4<p) (bound : p≤o.K.length)
    (clear : ClearAt 4 p o.K)
    (old : ∀ y∈o.K.drop (p-1), ¬WideAt 4 y)
    (width : ∀ V, Test o V → Width (o.out V))
    (short : ∀ V, Test o V → ∀ t∈V,src t=4 → hd t<3 ∨ t.1.length≤4) :
    Acc JumpRequest o := by
  by_cases existsTest : ∃ V, Test o V
  · obtain ⟨U,test⟩ := existsTest
    have F := test.ren
    have g : Gate o 4 p := by
      refine ⟨by decide,gap,bound,earlier_four,?_,?_,clear,fun _ m y=>(old _ m y).elim,width⟩
      · intro x _ le
        by_cases sm : x≤2
        · rw [F.fix _ sm];omega
        rcases (show x=3 ∨ x=4 by omega) with rfl|rfl <;> omega
      intro x z _ _ l eq
      apply cheap_four
      by_cases sm : z≤2
      · rw [F.fix _ sm];omega
      have h : x≤3 := by
        by_contra! u
        have : 4<x := by
          by_contra! l
          rw [show x=4 by omega,f4] at eq;omega
        rw [F.shift x (by omega)] at eq;omega
      have : z=3 := by omega
      rw [this,f3];omega
    apply g.short
    intro V v t m l e
    apply short V v t m
    by_contra ne
    by_cases sm : src t≤2
    · rw [F.fix _ sm] at e;omega
    have : src t=3 := by omega
    rw [this,f3] at e;omega
  exact jump_iff.mp (fun V v=>(existsTest ⟨V,v⟩).elim)

theorem ranked_move_four {H K : Pat} {f : ℕ→ℕ} {S : ℕ→Prop}
    (n : H.length=4) (F : Ren H.length K.length S f) (f3 : f 3=4) (f4 : f 4=p)
    (gap : 4<p) (bound : p≤K.length) (clear : ClearAt 4 p K)
    (old : ∀ y∈K.drop (p-1), ¬WideAt 4 y) (bh : base<+:H) (vk : Valid K) (ak : Ranked K)
    (v : Valid (H++V)) (c : Clean (H++V)) (a : Ranked (H++V)) (s : OnRows S V)
    (short : ∀ t∈V,src t=4 → hd t<3 ∨ t.1.length≤4)
    (d : Six (K++V.map (mapRow f))) : Ranked (K++V.map (mapRow f)) := by
  let o : Op := ⟨H,K,S,f,fun U=>U=V⟩
  have t : Test o V := ⟨F,bh,vk.starts,(ranked_iff_acc vk).mp ak,rfl,s,v,c,
    (ranked_iff_acc v).mp a,d.1,d.2.1⟩
  have acc := move_four (o:=o) n f3 f4 gap bound clear old
    (fun _ u=>by rw [show _=V from u.allowed];exact d.2.2)
    (fun _ u=>by rw [show _=V from u.allowed];exact short)
  exact (ranked_iff_acc d.1).mpr (jump_red acc _ t)

#print axioms narrow_back
#print axioms Gate.close
#print axioms Gate.short
#print axioms earlier_four
#print axioms move_four
#print axioms ranked_move_four
end LogicUnity.Lanes.AstraA8.Transform
