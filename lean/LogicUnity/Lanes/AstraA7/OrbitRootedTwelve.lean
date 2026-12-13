import LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay
import LogicUnity.Lanes.AstraA7.OrbitRootDonorView

/-! A balanced twelve-entry cap reads a genuinely
higher donor. The two predecessor edges it uses are
provided by the rooted world, not inferred from widths. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {l o : Site} {S V : Pat} {X : StackMark} {H : List ℕ}
variable {a i j h b c p q : ℕ} {f : ℕ→ℕ}

def capTwelve (l : Site) (a i j h b c p q : ℕ) : R :=
  ([l.h,l.b,l.c,a,i,j,h,b,c,p,q,q+1],6)

noncomputable def rootStackDeck (x : StackMark) (hh : rootStackWorld.top x < h)
    (hb : h < b) (bc : b < c) : Deck :=
  ⟨sample root_stack_per x,[],h,b,c,hh,hb,bc⟩

private theorem root_stack_prior {hh : rootStackWorld.top X < h} {hb : h < b} {bc : b < c}
    (m : Across (.up (rootStackDeck X hh hb bc)) o f) :
    ∃ x : StackMark, StackMap X x f ∧ rootStackWorld.top x < o.h ∧
      View rootStackWorld x arena o ∧
      ∀ g : ℕ→ℕ,(∀ u,u < x.site.h → g u=u) → Prior x.site o g := by
  cases o with
  | start => exact False.elim m.prev
  | up d =>
    obtain ⟨u,rel,view⟩ := m.prev
    let x := visit rootStackWorld X u
    have project : View rootStackWorld x d.M.world d.x :=
      (visit_view root_stack_per X u).trans view
    refine ⟨x,rel,project.size.trans_lt d.hh,project.trans (prior_view d),fun g fixed=>?_⟩
    exact prior_substitution (f:=id) (s:=g) (Across.fixed x.site (fun _ _=>rfl))
      ((root_stack_forget x).trans project) fixed

private theorem twelve_layout (lc : l.c < a) (ai : a < i) (ij : i < j) (jh : j < h)
    (hb : h < b) (bc : b < c) (cp : c < p) (pq : p < q) :
    let t := capTwelve l a i j h b c p q
    hd t=l.h ∧ cutLo t=i ∧ cutHi t=j ∧
    CapMap t l.h=h ∧ CapMap t l.b=b ∧ CapMap t l.c=c ∧ CapMap t a=p := by
  obtain ⟨lh,lb,_⟩ := l.ord
  simp [capTwelve,hd,cutLo,cutHi,CapMap,List.idxOf,List.findIdx_cons,fromEnd,
    show ¬l.b < l.h by omega,show ¬l.c < l.h by omega,show ¬a < l.h by omega,
    show l.h < i by omega,show l.b < i by omega,show l.c < i by omega,
    beq_false_of_ne lh.ne,beq_false_of_ne (lh.trans lb).ne,beq_false_of_ne lb.ne,
    beq_false_of_ne (lh.trans (lb.trans lc)).ne,beq_false_of_ne (lb.trans lc).ne,beq_false_of_ne lc.ne,ai]

private theorem move_keep {Z : Pat} {i j : ℕ} (a : V++S<+:Z)
    (pin : 0 < i) (inS : i ≤ (V++S).length) (edge : predecessor (V++S) i=j) :
    predecessor Z i=j := by
  obtain ⟨D,e⟩ := a
  unfold predecessor at *
  rwa [←e,List.getD_append _ _ _ _ (by omega)]

theorem root_twelve_sound {hh : rootStackWorld.top X < h} {hb : h < b} {bc : b < c}
    (shape : X.aims=H++[j,i,a])
    (ar : Across (.up (rootStackDeck X hh hb bc)) o f) (tm : Tail q f)
    (low : f p < f q) (recv : rooted 1 o [f p] S) (ad : o.c+S.length=f q) :
    AnchorSound o (S++tr f [capTwelve X.site a i j h b c p q]) := by
  obtain ⟨x,m,front,proj,prior⟩ := root_stack_prior ar
  let l := x.site
  let a' := f a
  let i' := f i
  let j' := f j
  have xx : x.aims=H.map f++[j',i',a'] := by
    rw [←m.aims,shape,List.map_append];rfl
  have co := x.order
  rw [xx] at co
  have chain := (List.pairwise_append.mp co).2.1
  have ij : i' < j' := (List.pairwise_cons.mp chain).1 _ (by simp)
  have ai : a' < i' := (List.pairwise_cons.mp ((List.pairwise_cons.mp chain).2)).1 _ (by simp)
  have ca : l.c < a' := x.earlier _ (by simp [xx])
  have jh : j' < o.h := (x.mem_bound (by simp [xx] : j'∈x.aims)).trans_lt front
  obtain ⟨hb',bc',op⟩ := o.ord
  have cp : o.c < f p := (rooted_order recv).2.2 _ (by simp)
  let r := capTwelve l a' i' j' o.h o.b o.c (f p) (f q)
  have ah : f h=o.h := ar.h
  have ab : f b=o.b := ar.b
  have ac : f c=o.c := ar.c
  have xr : tr f [capTwelve X.site a i j h b c p q]=[r] := by
    simp [tr,mapRow,capTwelve,r,a',i',j',l,m.site.h,m.site.b,m.site.c,ah,ab,ac,tm.add]
  rw [xr]
  have hs := (rooted_usable _).rich recv |>.get
  have layout : hd r=l.h ∧ cutLo r=i' ∧ cutHi r=j' ∧
      CapMap r l.h=o.h ∧ CapMap r l.b=o.b ∧ CapMap r l.c=o.c ∧ CapMap r a'=f p :=
    twelve_layout ca ai ij jh hb' bc' cp low
  obtain ⟨hdEq,lo,hi,fh,fb,fc,fa⟩ := layout
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro v mv
    rcases List.mem_append.mp mv with yes|yes
    · exact hs.safe _ yes
    obtain rfl := List.mem_singleton.mp yes
    have := l.ord.1
    have := l.ord.2.1
    simp [r,capTwelve,suitable,gapHi];omega
  · intro v mv su
    rcases List.mem_append.mp mv with yes|yes
    · exact hs.high _ yes su
    obtain rfl := List.mem_singleton.mp yes
    simp [r,capTwelve,suitable] at su
  apply ready_step
  intro V ctx pin valid stable
  rw [←List.append_assoc] at valid stable
  let Z := V++S
  have stableZ : Stable Z := stable_prefix valid stable (List.prefix_append ..)
  obtain ⟨U,K,uReal,uPin,w,pre⟩ := proj.real ctx
  change rooted x.aims.length l x.aims K at w
  have oldEdges := rooted_edges w uPin (pre.trans (List.prefix_append V S))
  rw [xx] at w oldEdges
  have strip (L : List ℕ) : Edges Z l.c (L++[j',i',a']) → predecessor Z a'=l.c := by
    induction L with
    | nil => intro e; exact e.2.2.1
    | cons y ys ih => intro e; exact ih e.2
  have oldA := strip _ oldEdges
  have UP : U++K<+:Z := pre.trans (List.prefix_append V S)
  have upin : U.length+1=l.c := uPin
  have len : l.c ≤ (U++K).length := by
    have n := ((rooted_usable _).rich w).pos
    simp only [List.length_append];omega
  have oldB : predecessor Z l.c=l.b :=
    move_keep UP (by have := l.ord.2.2;omega) len
      (((rooted_usable _).rich w).get.anchor.predecessor uPin)
  have newC : predecessor Z o.c=o.b := hs.anchor.predecessor pin
  have newP : predecessor Z (f p)=o.c := (rooted_edges recv pin (List.prefix_refl _)).1
  have keys : ∀ u∈l.h::l.b::l.c::[a'],u∈r.1 := by simp [r,capTwelve]
  have stops : NamedStops r Z [l.c,a'] := by
    intro u hu
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu
    rcases hu with rfl|rfl
    · rw [oldB,fc,fb,newC]
      exact ⟨⟨by rw [hi];have := l.ord.2.1;omega,.inr (.inl (keys _ (by simp)))⟩,le_rfl⟩
    · rw [oldA,fa,fc,newP]
      exact ⟨⟨by rw [hi];omega,.inr (.inl (keys _ (by simp)))⟩,le_rfl⟩
  have relCap : Across l o (CapMap r) := ⟨prior _ (fun _ u=>by rw [CapMap,if_pos (hdEq.symm ▸ u)]),fh,fb,fc⟩
  have sz : o.c+S.length=Z.length+1 := by simp only [Z,List.length_append];omega
  have seed : rooted [a'].length o ([a'].map (CapMap r)) S := by rw [List.length_singleton,List.map_cons,List.map_nil,fa]; exact recv
  obtain ⟨D,_,branch,next⟩ := reattach_rooted_interval (H.map f) [] [a'] w
    (pre.trans (List.prefix_append V S)) uPin valid stableZ (show 7 ≤ r.1.length by change 7 ≤ 12;decide)
    lo hi hdEq keys relCap seed sz stops
  refine ⟨_,by rw [←List.append_assoc];exact branch,fun _=>?_⟩
  exact ⟨S++tr (CapMap r) D,List.append_assoc ..,(rooted_usable _).rich next⟩

theorem rooted_w12 {hh : rootStackWorld.top X < h} {hb : h < b} {bc : b < c}
    (shape : X.aims=H++[j,i,a]) :
    Allows (rooted 1) (.up (rootStackDeck X hh hb bc)) [p] q
      [capTwelve X.site a i j h b c p q] := by
  refine ⟨by simp,fun o f ar tm _ low S ad recv=>?_⟩
  exact root_twelve_sound shape ar tm (low _ (by simp)) recv ad

#print axioms rooted_w12
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
