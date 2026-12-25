import LogicUnity.CrossRepo.DotRankMovingHeaderPairAlias
import LogicUnity.CrossRepo.DotRankD2OuterCloseRaw

/-! Save an actual odd width-five close2 tile as a donor.
Unlike pair aliases its copied suitable row is quiet only when
the receiving predecessor of the last input is certified. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open LogicUnity.Lanes.AstraA
open DotRankWidthFiveReplay (close2)

structure DotCloseDonor where
  site : Site
  base : ℕ
  root : ℕ
  pairAt : ℕ
  cb : site.c ≤ base
  bi : base < root
  ia : root < pairAt

namespace DotCloseDonor

def source (X:DotCloseDonor):ℕ:=X.pairAt+1
def stop (X:DotCloseDonor):ℕ:=X.pairAt+2
def tile (X:DotCloseDonor):Row×ℕ:=close2 X.base X.root X.pairAt

def real (X:DotCloseDonor) (P:Pat):Prop :=
  ∃ V U,X.site.real V ∧ V<+:U ∧ U.length+1=X.source ∧ U++[X.tile]<+:P

structure Mor (X Y:DotCloseDonor) (f:ℕ→ℕ):Prop where
  site : Across X.site Y.site f
  base : f X.base=Y.base
  root : f X.root=Y.root
  pairAt : f X.pairAt=Y.pairAt
  source : f X.source=Y.source
  stop : f X.stop=Y.stop

theorem Mor.comp {X Y Z:DotCloseDonor} {f g:ℕ→ℕ} (a:Mor X Y f) (b:Mor Y Z g):
    Mor X Z (g∘f) :=
  ⟨a.site.comp b.site,by simp [a.base,b.base],by simp [a.root,b.root],
    by simp [a.pairAt,b.pairAt],by simp [a.source,b.source],by simp [a.stop,b.stop]⟩
end DotCloseDonor

def dotCloseWorld:World where
  Ctx:=DotCloseDonor
  top X:=X.stop
  real:=DotCloseDonor.real
  mor:=DotCloseDonor.Mor
  high X:=by unfold DotCloseDonor.stop;have :=X.site.ord;have :=X.cb;have :=X.bi;have :=X.ia;omega
  fix:=by
    intro X f same
    have :=X.site.ord;have :=X.cb;have :=X.bi;have :=X.ia
    have ss:X.source≤X.stop:=by simp [DotCloseDonor.source,DotCloseDonor.stop]
    change DotCloseDonor.Mor X X f
    refine ⟨Across.fixed X.site (fun u hu=>same _ (by unfold DotCloseDonor.stop;omega)),
      same _ (by unfold DotCloseDonor.stop;omega),same _ (by unfold DotCloseDonor.stop;omega),
      same _ (by unfold DotCloseDonor.stop;omega),same _ ss,same _ le_rfl⟩
  comp:=DotCloseDonor.Mor.comp

theorem dot_close_per:Persistent dotCloseWorld:=by
  rintro X P Q ⟨V,U,r,pin,atU,pre⟩ pr
  exact ⟨V,U,r,pin,atU,pre.trans pr⟩

theorem dot_close_forget (X:DotCloseDonor):View arena X.site dotCloseWorld X:=by
  refine ⟨fun l y=>l=y.site,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl
    change y.site.c ≤ y.stop
    unfold DotCloseDonor.stop
    have :=y.cb;have :=y.bi;have :=y.ia;omega
  · rintro _ y _ rfl ⟨V,U,r,pin,atU,pre⟩
    exact arena_per _ _ _ r (pin.trans ((List.prefix_append ..).trans pre))
  · rintro _ _ y _ rfl m
    exact ⟨y.site,m.site,rfl⟩

def DotClosePrior (X:DotCloseDonor):Site→Prop
  | .start=>False
  | .up d=>View dotCloseWorld X d.M.world d.x

theorem DotClosePrior.front {X:DotCloseDonor} {l:Site} (q:DotClosePrior X l):
    dotCloseWorld.top X<l.h:=by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (View.size q).trans_lt d.hh

theorem DotClosePrior.real {X:DotCloseDonor} {l:Site} (q:DotClosePrior X l):
    View dotCloseWorld X arena l:=by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (show View dotCloseWorld X d.M.world d.x from q).trans (prior_view d)

theorem DotClosePrior.rebase {X:DotCloseDonor} {l o:Site} {f:ℕ→ℕ}
    (q:DotClosePrior X l) (a:Prior l o f):
    ∃ Y:DotCloseDonor,DotCloseDonor.Mor X Y f∧DotClosePrior Y o:=by
  cases l with
  | start=>exact False.elim q
  | up d=>
    cases o with
    | start=>exact False.elim a
    | up e=>
      obtain ⟨y,m,v⟩:=a
      obtain ⟨z,rel,projection⟩:=(show View dotCloseWorld X d.M.world d.x from q).back m
      exact ⟨z,rel,projection.trans v⟩

theorem DotClosePrior.substitute {X:DotCloseDonor} {o:Site} (q:DotClosePrior X o)
    (f:ℕ→ℕ) (fix:∀ u,u<X.site.h→f u=u):Prior X.site o f:=by
  cases o with
  | start=>exact False.elim q
  | up d=>
    exact prior_substitution (f:=id) (s:=f) (Across.fixed X.site (fun _ _=>rfl))
      ((dot_close_forget X).trans q) fix

def dotCloseAlias (X:DotCloseDonor) (o:Site) (b i a:ℕ):Row×ℕ:=
  columns [X.site.h,X.site.b,X.base,X.root,X.pairAt] [o.h,o.b,b,i,a]
    X.source [X.stop] (a+1)

def DotCloseMode (o:Site) (b i a:ℕ) (r:Row×ℕ):Prop:=
  ∃ X:DotCloseDonor,DotClosePrior X o∧r=dotCloseAlias X o b i a

theorem dot_close_alias_rebase {l o:Site} {b i a:ℕ} {f:ℕ→ℕ} {r:Row×ℕ}
    (q:DotCloseMode l b i a r) (pr:Prior l o f)
    (fh:f l.h=o.h) (fb:f l.b=o.b) (t:Tail a f):
    DotCloseMode o (f b) (f i) (f a) (mapRow f r):=by
  obtain ⟨X,old,rfl⟩:=q
  obtain ⟨Y,m,new⟩:=old.rebase pr
  refine ⟨Y,new,?_⟩
  have e:=List.singleton_inj.mp (columns_translate f
    [X.site.h,X.site.b,X.base,X.root,X.pairAt] [l.h,l.b,b,i,a] [X.stop] X.source (a+1) (t.after (by omega)))
  simp only [List.map_cons,List.map_nil,m.site.h,m.site.b,m.base,m.root,m.pairAt,m.source,m.stop,fh,fb,t.add] at e
  exact e

theorem dot_close_alias_even (X:DotCloseDonor) (o:Site) (b i a:ℕ):
    suitable (dotCloseAlias X o b i a).1=false:=
  columns_balanced_even _ _ _ _ _ (by simp)

#print axioms dot_close_per
#print axioms DotClosePrior.rebase
#print axioms dot_close_alias_rebase
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
