import LogicUnity.Lanes.AstraA7.OrbitAllNativeStages

/-! A sampled stack with one actual native donor interval recorded,
rather than just the predecessor edges of an untyped rooted stack.
The extra data survives every view and is used for a moving paired
read of the donor. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

structure DotNativeDonor where
  mark : StackMark
  newer : List ℕ
  stop : ℕ
  source : ℕ
  older : List ℕ
  shape : mark.aims=newer++stop::source::older
  length : source+older.length+1=stop

namespace DotNativeDonor

def real (x:DotNativeDonor) (P:Pat) : Prop :=
    x.mark.rootReal P ∧ ∃ U,U.length+1=x.source ∧
      U++proposedStage x.mark.site x.older x.source 0<+:P

structure Mor (x y:DotNativeDonor) (f:ℕ→ℕ) : Prop where
  stack : StackMap x.mark y.mark f
  src : f x.source=y.source
  dst : f x.stop=y.stop
  older : x.older.map f=y.older

theorem src_mem (x:DotNativeDonor) : x.source∈x.mark.aims:=by simp [x.shape]
theorem dst_mem (x:DotNativeDonor) : x.stop∈x.mark.aims:=by simp [x.shape]
theorem older_mem (x:DotNativeDonor) {a:ℕ} (h:a∈x.older) : a∈x.mark.aims:=by simp [x.shape,h]

theorem Mor.comp {x y z:DotNativeDonor} {f g:ℕ→ℕ} (a:Mor x y f) (b:Mor y z g) :
    Mor x z (g∘f) := ⟨a.stack.comp b.stack,by simp [a.src,b.src],by simp [a.dst,b.dst],
      by rw [←List.map_map,a.older,b.older]⟩

end DotNativeDonor

def dotNativeWorld : World where
  Ctx := DotNativeDonor
  top x := rootStackWorld.top x.mark
  real := DotNativeDonor.real
  mor := DotNativeDonor.Mor
  high x := rootStackWorld.high x.mark
  fix := by
    intro x f same
    change DotNativeDonor.Mor x x f
    refine ⟨rootStackWorld.fix same,same _ (x.mark.mem_bound x.src_mem),
      same _ (x.mark.mem_bound x.dst_mem),?_⟩
    conv_rhs=>rw [←List.map_id x.older]
    exact List.map_congr_left fun a ma=>same _ (x.mark.mem_bound (x.older_mem ma))
  comp := DotNativeDonor.Mor.comp

theorem dot_native_per : Persistent dotNativeWorld := by
  rintro x P Q ⟨r,U,atU,pre⟩ pr
  exact ⟨root_stack_per _ _ _ r pr,U,atU,pre.trans pr⟩

theorem dot_native_forget (x:DotNativeDonor) : View rootStackWorld x.mark dotNativeWorld x := by
  refine ⟨fun l y=>l=y.mark,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl
    exact le_rfl
  · rintro _ y _ rfl real
    exact real.1
  · rintro _ _ y _ rfl m
    exact ⟨y.mark,m.stack,rfl⟩

noncomputable def dotNativeDeck (x:DotNativeDonor)
    {h b c:ℕ} (hh:dotNativeWorld.top x<h) (hb:h<b) (bc:b<c) : Deck :=
  ⟨sample dot_native_per x,[],h,b,c,hh,hb,bc⟩

theorem dot_native_prior {X:DotNativeDonor} {h b c:ℕ}
    {hh:dotNativeWorld.top X<h} {hb:h<b} {bc:b<c}
    {o:Site} {f:ℕ→ℕ} (m:Across (.up (dotNativeDeck X hh hb bc)) o f) :
    ∃ x:DotNativeDonor,DotNativeDonor.Mor X x f ∧ dotNativeWorld.top x<o.h ∧
      View dotNativeWorld x arena o ∧
      ∀ g:ℕ→ℕ,(∀ u,u<x.mark.site.h→g u=u)→Prior x.mark.site o g := by
  cases o with
  | start=>exact False.elim m.prev
  | up d=>
    obtain ⟨u,rel,view⟩:=m.prev
    let x:=visit dotNativeWorld X u
    have project:View dotNativeWorld x d.M.world d.x:=
      (visit_view dot_native_per X u).trans view
    refine ⟨x,rel,project.size.trans_lt d.hh,project.trans (prior_view d),fun g fixed=>?_⟩
    exact prior_substitution (f:=id) (s:=g) (Across.fixed x.mark.site (fun _ _=>rfl))
      (((root_stack_forget x.mark).trans (dot_native_forget x)).trans project) fixed

#print axioms dot_native_per
#print axioms dot_native_forget
#print axioms dot_native_prior
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
