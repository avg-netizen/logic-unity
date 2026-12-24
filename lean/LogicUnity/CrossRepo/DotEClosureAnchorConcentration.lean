import LogicUnity.CrossRepo.DotEClosureAnchorSucc
import LogicUnity.CrossRepo.JointPinsRaiseMaximum

namespace LogicUnity.CrossRepo.DotEClosureAnchorConcentration
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosure
open SubtleOmega
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {b w x y m a ell : Ω}

local notation "G" => Response 2 (triple b x a) (triple b y a) E E

/-- The least threshold not forced by a finite test is a genuine
limit if the target is least among post-pivot motions. This is
a global finite-response compactness obstruction, not a bound on
the length of a moving chain. -/
theorem least_unmarked_limit (Q : Motion b a x y) (bw : b<w) (wx:w<x)
    (ym:y<m) (M:Marked G a w w)
    (Min:∀ z q,w≤z→z<x→q<m→¬Motion b a z q) :
    ∃ ell, w<ell ∧ ell≤x ∧ (∀ z<ell,Marked G a z x) ∧
      ¬Marked G a ell x ∧ (∀ z<ell,∃ s,z<s∧s<ell) := by
  classical
  have nx : ¬Marked G a x x := by
    rintro ⟨A,Al,H⟩
    let F := A ∪ {x,y}
    obtain ⟨f,P⟩ := Q.2.respond F (by
      intro z hz
      rcases Finset.mem_union.mp hz with h|h
      · exact Al _ h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      exacts [Q.1.trans Q.hi,Q.hi])
    have fy:f y=x:=P.pin 1 (by decide) (by simp [F,triple,cons])
    exact (H F f P Finset.subset_union_left).not_gt
      ((P.mono _ (by simp [F]) _ (by simp [F]) Q.1).trans_eq fy)
  let S : Set Ω := {p | ¬Marked G a p x}
  obtain ⟨ell,unmark,least⟩ := wellFounded_lt.has_min S ⟨x,nx⟩
  have mark : ∀ z<ell,Marked G a z x := by
    intro z zl
    by_contra N
    exact least z N zl
  have lx:ell≤x:=le_of_not_gt (fun h=>least x nx h)
  have wl:w<ell:=by
    by_contra! lw
    obtain ⟨A,Al,H⟩:=M
    apply unmark
    refine ⟨A∪{w,x},?_,?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz|hz
      · exact Al _ hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      exacts [wx.trans (Q.1.trans Q.hi),Q.1.trans Q.hi]
    intro F f P I
    exact lw.trans ((H F f P (Finset.subset_union_left.trans I)).trans
      (P.mono _ (I (by simp)) _ (I (by simp)) wx).le)
  refine ⟨ell,wl,lx,mark,unmark,?_⟩
  intro z zl
  by_contra! no
  have K:z⋖ell:=⟨zl,fun s zs sl => (no s zs).not_gt sl⟩
  have wz:w≤z:=le_of_not_gt (fun zw=>K.2 zw wl)
  have zx:z<x:=zl.trans_le lx
  obtain ⟨A,Al,H⟩:=mark z zl
  have N : ¬Marked G a ell x := unmark
  unfold Marked at N
  push Not at N
  apply Min z x wz zx (Q.1.trans ym)
  refine ⟨zx,unfold_E.mpr ⟨trip_shape (bw.trans_le wz) zx.le (Q.1.trans Q.hi),?_⟩⟩
  intro F Fl
  let T:=F∪A∪{x}
  obtain ⟨B,f,P,I,U⟩:=N T (by
    intro v hv
    simp only [T,Finset.mem_union,Finset.mem_singleton] at hv
    rcases hv with (h|h)|rfl
    exacts [Fl _ h,Al _ h,Q.1.trans Q.hi])
  have subF:F⊆B:=Finset.subset_union_left.trans (Finset.subset_union_left.trans I)
  have subA:A⊆B:=Finset.subset_union_right.trans (Finset.subset_union_left.trans I)
  have fx:f x=z:=(K.le_of_lt U).antisymm (H B f P subA)
  refine ⟨f,fun _ p _ q l=>P.mono _ (subF p) _ (subF q) l,
    fun _ p l=>P.fix _ (subF p) l,?_,fun _ p=>P.bound _ (subF p),
    fun n s t e onF=>P.keep n s t e (fun i hi=>⟨subF (onF i hi).1,subF (onF i hi).2⟩)⟩
  intro i hi pi
  interval_cases i
  · exact P.pin 0 (by decide) (subF pi)
  · exact fx
  · exact ((lt_irrefl a) (Fl a pi)).elim

/-- A fixed successor cap supplies a bound on images of the cap;
finite response tests can carry arbitrary additional requests. -/
theorem cap_response (Q:Motion b a x y) (K:m⋖a) (ym:y<m)
    (L:PrefixLevel b m) (N:¬Marked G a ell x)
    (F:Finset Ω) (Fl:∀ z∈F,z<a) :
    ∃ B f,F⊆B ∧ x∈B ∧ m∈B ∧ G B f ∧ f x<ell ∧ f m=m := by
  classical
  obtain ⟨A,Al,H⟩:=L
  let T:=F∪A∪{x,m}
  unfold Marked at N
  push Not at N
  obtain ⟨B,f,P,I,h⟩:=N T (by
    intro z hz
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with (g|g)|rfl|rfl
    exacts [Fl _ g,(Al _ g).trans_lt K.lt,Q.1.trans (ym.trans K.lt),K.lt])
  have subF:F⊆B:=Finset.subset_union_left.trans (Finset.subset_union_left.trans I)
  have subA:A⊆B:=Finset.subset_union_right.trans (Finset.subset_union_left.trans I)
  have hx:x∈B:=I (by simp [T])
  have hm:m∈B:=I (by simp [T])
  let PC : PosCopy a b B f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have fp:m≤f m:=H B subA a b f PC (by
    intro z hz zb
    rcases zb.eq_or_lt with rfl|zb
    · exact P.pin 0 (by decide) hz
    · exact P.fix _ hz zb)
  exact ⟨B,f,subF,hx,hm,P,h,(K.le_of_lt (P.bound _ hm)).antisymm fp⟩

/-- If the moved target is a root reaching the cap, the
concentration limit is itself a cofinal root with the same cap.
All uses of cofinality here are actual positive Reach, not CB rank. -/
theorem concentration_roots (Q:Motion b a x y) (K:m⋖a) (ym:y<m)
    (L:PrefixLevel b m) (R:Reach x m)
    (wl:w<ell) (lx:ell≤x) (Marks:∀ z<ell,Marked G a z x)
    (N:¬Marked G a ell x) (Lim:∀ z<ell,∃ s,z<s∧s<ell) :
    (∀ z<ell,∃ v,z<v∧v<ell∧Reach v m) ∧ Reach ell m := by
  classical
  have roots : ∀ z<ell,∃ v,z<v∧v<ell∧Reach v m := by
    intro z zl
    obtain ⟨s,zs,sl⟩:=Lim z zl
    obtain ⟨A,Al,H⟩:=Marks s sl
    obtain ⟨B,f,I,hx,hm,P,fx,fm⟩:=cap_response Q K ym L N A Al
    refine ⟨f x,zs.trans_le (H B f P I),fx,?_⟩
    have R' := P.keep 0 (fun _=>x) (fun _=>m) R (fun _ _=>⟨hx,hm⟩)
    exact fm ▸ R'
  refine ⟨roots,?_⟩
  have lm:ell<m:=lx.trans_lt (Q.1.trans ym)
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _=>lm.le⟩,?_⟩
  intro F Fl
  let T:=insert w (F.filter (·<ell))
  have Tne:T.Nonempty:=⟨w,by simp [T]⟩
  let z:=T.max' Tne
  have zl:z<ell:=by
    have mem:=T.max'_mem Tne
    simp only [T,Finset.mem_insert,Finset.mem_filter] at mem
    rcases mem with eq|⟨_,h⟩
    · exact eq.trans_lt wl
    · exact h
  obtain ⟨v,zv,vl,Rv⟩:=roots z zl
  obtain ⟨f,P⟩:=Rv.respond F Fl
  refine ⟨f,P.mono,?_,?_,fun _ p=>(P.bound _ p).trans vl,P.keep⟩
  · intro u hu ul
    exact P.fix _ hu ((T.le_max' u (by simp [T,hu,ul])).trans_lt zv)
  · intro i hi hu
    exact (lt_irrefl _ (Fl _ hu)).elim

/-- Upward top repair is available at the concentration point,
but only after truncating at the moved coordinate. In particular,
the nontrivial case ell<x produces a true smaller-roof motion.
It does not yet lift it back to a=m+1. -/
theorem concentration_lower_motion (Q:Motion b a x y) (K:m⋖a) (ym:y<m)
    (L:PrefixLevel b m) (R:Reach x m)
    (bl:b<ell) (lx:ell<x) (N:¬Marked G a ell x)
    {xnext:Ω} (Kx:x⋖xnext) : Motion b xnext ell x := by
  classical
  refine ⟨lx,unfold_E.mpr ⟨trip_shape bl lx.le Kx.lt,?_⟩⟩
  intro F Fl
  have low : ∀ z∈F,z≤x := fun z hz=>Kx.le_of_lt (Fl z hz)
  obtain ⟨B,f,I,hx,hm,P,fx,fm⟩:=cap_response Q K ym L N F
    (fun z hz=>(low z hz).trans_lt (Q.1.trans Q.hi))
  have R' : Reach (f x) m := by
    have H:=P.keep 0 (fun _=>x) (fun _=>m) R (fun _ _=>⟨hx,hm⟩)
    exact fm ▸ H
  have Rx:Reach (f x) ell:=R'.lower fx.le (lx.le.trans (Q.1.trans ym).le)
  have O:OrderOn F f:=fun _ a _ b h=>P.mono _ (I a) _ (I b) h
  let g:=Function.update f x ell
  refine ⟨g,O.top low fx.le,?_,?_,?_,?_⟩
  · intro z hz zb
    exact (Function.update_of_ne (zb.trans (bl.trans lx)).ne _ _).trans (P.fix _ (I hz) zb)
  · intro i hi hz
    interval_cases i
    · exact (Function.update_of_ne (bl.trans lx).ne _ _).trans (P.pin 0 (by decide) (I hz))
    · exact Function.update_self ..
    · exact (lt_irrefl _ (Fl _ hz)).elim
  · intro z hz
    rcases (low z hz).eq_or_lt with eq|zx
    · subst z
      exact (show g x=ell from Function.update_self ..).trans_lt (lx.trans Kx.lt)
    exact (show g z=f z from Function.update_of_ne zx.ne _ _).trans_lt
      ((P.mono _ (I hz) _ hx zx).trans (fx.trans (lx.trans Kx.lt)))
  · intro n s t e onF
    exact (top_iff O low onF Rx).mpr (P.keep n s t e (fun i hi=>⟨I (onF i hi).1,I (onF i hi).2⟩))

/-- The limit concentration already gives a genuine relative age
at the smaller roof, without assuming that x reaches the cap. -/
theorem concentration_age (Q:Motion b a x y) (bl:b<ell) (lx:ell≤x)
    (N:¬Marked G a ell x) : Age b ell x := by
  classical
  unfold Marked at N
  push Not at N
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j ij jj
    obtain rfl : i=0 := by omega
    obtain rfl : j=1 := by omega
    exact bl
  · intro i j ij jj
    obtain rfl : i=0 := by omega
    obtain rfl : j=1 := by omega
    exact bl.trans_le lx
  · intro i hi
    interval_cases i
    exacts [le_rfl,lx]
  intro F Fl
  let T:=insert x F
  obtain ⟨B,f,P,I,fx⟩:=N T (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    exacts [Q.1.trans Q.hi,(Fl _ hz).trans (Q.1.trans Q.hi)])
  have sub:F⊆B:=(Finset.subset_insert _ _).trans I
  have hx:x∈B:=I (by simp [T])
  refine ⟨f,fun _ p _ q l=>P.mono _ (sub p) _ (sub q) l,
    fun _ p l=>P.fix _ (sub p) l,?_,?_,
    fun n s t e onF=>P.keep n s t e (fun i hi=>⟨sub (onF i hi).1,sub (onF i hi).2⟩)⟩
  · intro i hi pi
    interval_cases i
    · exact P.pin 0 (by decide) (sub pi)
    · exact (lt_irrefl _ (Fl _ pi)).elim
  · intro z hz
    exact (P.mono _ (sub hz) _ hx (Fl _ hz)).trans fx

/-- A finite PrefixLevel certificate at m bounds all proper roots
that can reach m. The proof changes only the maximum of that
finite certificate, using exact upward top repair in reverse. -/
theorem roof_roots_not_cofinal (bm:b<m) (K:m⋖a) (L:PrefixLevel b m) :
    ¬ReachCofinal m m := by
  classical
  intro Cof
  obtain ⟨A,Al,H⟩:=L
  let T:=insert b (A.filter (·<m))
  have Tne:T.Nonempty:=⟨b,by simp [T]⟩
  let z:=T.max' Tne
  have zm:z<m:=by
    have mem:=T.max'_mem Tne
    simp only [T,Finset.mem_insert,Finset.mem_filter] at mem
    rcases mem with eq|⟨_,h⟩
    · exact eq.trans_lt bm
    · exact h
  obtain ⟨r,zr,rm,R⟩:=Cof z zm
  have br:b<r:=(T.le_max' b (by simp [T])).trans_lt zr
  let F:=insert m A
  have low:∀ x∈F,x≤m:=by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    exacts [le_rfl,Al _ hx]
  have small:∀ x∈F,x<m→x<r:=by
    intro x hx xm
    have xa:x∈A:=(Finset.mem_insert.mp hx).resolve_left xm.ne
    exact (T.le_max' _ (by simp [T,xa,xm])).trans_lt zr
  let g:=Function.update id m r
  have O:OrderOn F g:=by
    intro x hx y hy xy
    have xm:=xy.trans_le (low _ hy)
    rw [show g x=x from Function.update_of_ne xm.ne _ _]
    rcases (low _ hy).eq_or_lt with eq|ym
    · subst y
      exact (show g m=r from Function.update_self ..).symm ▸ small _ hx xm
    · exact (show g y=y from Function.update_of_ne ym.ne _ _).symm ▸ xy
  have gm:g m=r:=Function.update_self ..
  have upd:Function.update g m m=id:=by
    funext x
    by_cases e:x=m
    · subst x; exact Function.update_self ..
    · rw [Function.update_of_ne e]
      exact Function.update_of_ne e _ _
  have Rg:Reach (g m) m:=gm.symm ▸ R
  have PC:PosCopy a b F g:=by
    refine ⟨O,?_,?_,?_⟩
    · intro x hx xb
      exact Function.update_of_ne (xb.trans bm).ne _ _
    · intro x hx
      rcases (low _ hx).eq_or_lt with eq|xm
      · subst x
        exact gm.trans_lt (rm.trans K.lt)
      · exact (show g x=x from Function.update_of_ne xm.ne _ _).trans_lt (xm.trans K.lt)
    · intro n s t e onF
      apply (top_iff O low onF Rg).mp
      rw [upd]
      simpa using e
  have ge:m≤g m:=H F (Finset.subset_insert _ _) a b g PC (by
    intro x hx xb
    exact Function.update_of_ne (xb.trans_lt bm).ne _ _)
  exact (gm ▸ ge).not_gt rm

/-- The proper common-cap roots at a real anchor successor have
an actual greatest root below the cap. In contrast, the bottom
simplification of the handoff does not have even one such root. -/
theorem greatest_proper_root (hreg:OmegaRegular Ω) (bm:b<m)
    (K:m⋖a) (L:PrefixLevel b m) (R:Reach b m) :
    ∃ r,b≤r∧r<m∧Reach r m∧∀ s,s<m→Reach s m→s≤r := by
  classical
  have N:=roof_roots_not_cofinal bm K L
  unfold ReachCofinal at N
  push Not at N
  obtain ⟨z,zm,H⟩:=N
  let S : Set Ω := {s | s<m ∧ Reach s m}
  let Upper : Set Ω := {r | ∀ s∈S,s≤r}
  have zu:z∈Upper:=by
    intro s hs
    exact le_of_not_gt (fun zs=>H s zs hs.1 hs.2)
  obtain ⟨r,ru,least⟩:=wellFounded_lt.has_min Upper ⟨z,zu⟩
  have br:b≤r:=ru b ⟨bm,R⟩
  have rm:r<m:=(le_of_not_gt (least z zu)).trans_lt zm
  have Rr:Reach r m:=by
    by_contra Nr
    have br':b<r:=br.lt_of_ne (fun eq=>Nr (eq ▸ R))
    refine Nr ((ReachCofinal.closed hreg ?_ br' rm.le))
    intro k kr
    have nk:k∉Upper:=fun ku=>least k ku kr
    change ¬∀ s∈S,s≤k at nk
    push Not at nk
    obtain ⟨s,hs,ks⟩:=nk
    exact ⟨s,ks,(ru s hs).lt_of_ne (fun eq=>Nr (eq ▸ hs.2)),hs.2⟩
  exact ⟨r,br,rm,Rr,fun s sm R=>ru s ⟨sm,R⟩⟩

#print axioms concentration_age
#print axioms roof_roots_not_cofinal
#print axioms greatest_proper_root

#print axioms least_unmarked_limit
#print axioms cap_response
#print axioms concentration_roots
#print axioms concentration_lower_motion
end LogicUnity.CrossRepo.DotEClosureAnchorConcentration
