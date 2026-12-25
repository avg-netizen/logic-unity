import LogicUnity.CrossRepo.DotRankMovingHeaderNativeWorld
import LogicUnity.CrossRepo.DotRankMovingHeaderRouteMacro

/-! Native donor provenance does not need an independently rooted
frame at its stop mark. Keep the actual site and literal native
source interval; arbitrary earlier named edges are only order data.
This is essential when the next actual row is a dependent pair. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

def DotNativeDonor.looseReal (X:DotNativeDonor) (P:Pat) : Prop :=
  ∃ V U,X.mark.site.real V ∧ V<+:U ∧ U.length+1=X.source ∧
    U++proposedStage X.mark.site X.older X.source 0<+:P

def dotLooseNativeWorld : World :=
  { dotNativeWorld with real:=DotNativeDonor.looseReal }

theorem dot_loose_native_per : Persistent dotLooseNativeWorld := by
  rintro X P Q ⟨V,U,r,pre,atU,src⟩ pr
  exact ⟨V,U,r,pre,atU,src.trans pr⟩

theorem dot_loose_native_forget (X:DotNativeDonor) : View arena X.mark.site dotLooseNativeWorld X := by
  refine ⟨fun l y=>l=y.mark.site,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl
    exact y.mark.base_bound
  · rintro _ _ _ rfl ⟨V,U,r,pin,atU,pre⟩
    exact arena_per _ _ _ r (pin.trans ((List.prefix_append ..).trans pre))
  · rintro _ _ y _ rfl m
    exact ⟨y.mark.site,m.stack.site,rfl⟩

/-- Previously rooted donors remain usable under this weaker world. -/
theorem dot_native_loosen (X:DotNativeDonor) : View dotLooseNativeWorld X dotNativeWorld X := by
  refine ⟨fun x y=>x=y,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ _ rfl;exact le_rfl
  · intro x y P e real
    subst x
    obtain ⟨⟨V,S,real,pin,_,pr⟩,U,atU,pre⟩:=real
    have vp:V<+:P:=(List.prefix_append ..).trans pr
    have up:U<+:P:=(List.prefix_append ..).trans pre
    have lt:y.mark.site.c<y.source:=y.mark.earlier _ y.src_mem
    exact ⟨V,U,real,List.prefix_of_prefix_length_le vp up (by omega),atU,pre⟩
  · rintro _ _ y _ rfl m
    exact ⟨y,m,rfl⟩

def DotLooseNativePrior (X:DotNativeDonor) : Site→Prop
  | .start=>False
  | .up d=>View dotLooseNativeWorld X d.M.world d.x

theorem DotLooseNativePrior.front {X:DotNativeDonor} {l:Site} (q:DotLooseNativePrior X l) :
    dotLooseNativeWorld.top X<l.h := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (View.size q).trans_lt d.hh

theorem DotLooseNativePrior.real {X:DotNativeDonor} {l:Site} (q:DotLooseNativePrior X l) :
    View dotLooseNativeWorld X arena l := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (show View dotLooseNativeWorld X d.M.world d.x from q).trans (prior_view d)

theorem DotLooseNativePrior.rebase {X:DotNativeDonor} {l o:Site} {f:ℕ→ℕ}
    (q:DotLooseNativePrior X l) (a:Prior l o f) :
    ∃ Y:DotNativeDonor,DotNativeDonor.Mor X Y f ∧ DotLooseNativePrior Y o := by
  cases l with
  | start=>exact False.elim q
  | up d=>
    cases o with
    | start=>exact False.elim a
    | up e=>
      obtain ⟨y,m,v⟩:=a
      obtain ⟨z,rel,projection⟩:=(show View dotLooseNativeWorld X d.M.world d.x from q).back m
      exact ⟨z,rel,projection.trans v⟩

theorem DotLooseNativePrior.map {X:DotNativeDonor} {l o:Site} {f:ℕ→ℕ}
    (q:DotLooseNativePrior X l) (a:Across l o f) :
    ∃ Y:DotNativeDonor,DotNativeDonor.Mor X Y f ∧ DotLooseNativePrior Y o := q.rebase a.prev

theorem DotNativePrior.loosen {X:DotNativeDonor} {l:Site} (q:DotNativePrior X l) :
    DotLooseNativePrior X l := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (dot_native_loosen X).trans q

noncomputable def dotLooseNativeDeck (X:DotNativeDonor) {h b c:ℕ}
    (hh:dotLooseNativeWorld.top X<h) (hb:h<b) (bc:b<c) : Deck :=
  ⟨sample dot_loose_native_per X,[],h,b,c,hh,hb,bc⟩

theorem dot_loose_prior_initial (X:DotNativeDonor) {h b c:ℕ}
    (hh:dotLooseNativeWorld.top X<h) (hb:h<b) (bc:b<c) :
    DotLooseNativePrior X (.up (dotLooseNativeDeck X hh hb bc)):=visit_view dot_loose_native_per X []

#print axioms dot_native_loosen
#print axioms DotLooseNativePrior.rebase
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
