import LogicUnity.CrossRepo.DotRankMovingHeaderAliasWorld

/-! Alias donors only need actual site provenance and a saved literal
row with its semantic macro mode. The next marked row need not
already be independently rooted. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {K:DotMacroClass}

def DotAliasDonor.looseReal (X:DotAliasDonor K) (P:Pat) : Prop :=
  ∃ V U,X.mark.site.real V ∧ V<+:U ∧ U.length+1=X.source ∧ U++[X.tile]<+:P

def dotLooseAliasWorld (K:DotMacroClass) : World :=
  { dotAliasWorld K with real:=DotAliasDonor.looseReal }

theorem dot_loose_alias_per : Persistent (dotLooseAliasWorld K) := by
  rintro X P Q ⟨V,U,r,pin,ad,pre⟩ pr
  exact ⟨V,U,r,pin,ad,pre.trans pr⟩

theorem dot_loose_alias_forget (X:DotAliasDonor K) : View arena X.mark.site (dotLooseAliasWorld K) X := by
  refine ⟨fun l y=>l=y.mark.site,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl
    exact y.mark.base_bound
  · rintro _ _ _ rfl ⟨V,U,r,pin,ad,pre⟩
    exact arena_per _ _ _ r (pin.trans ((List.prefix_append ..).trans pre))
  · rintro _ _ y _ rfl m
    exact ⟨y.mark.site,m.stack.site,rfl⟩

def DotLooseAliasPrior (X:DotAliasDonor K) : Site→Prop
  | .start=>False
  | .up d=>View (dotLooseAliasWorld K) X d.M.world d.x

theorem DotLooseAliasPrior.front {X:DotAliasDonor K} {l:Site} (q:DotLooseAliasPrior X l) :
    (dotLooseAliasWorld K).top X<l.h := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (View.size q).trans_lt d.hh

theorem DotLooseAliasPrior.real {X:DotAliasDonor K} {l:Site} (q:DotLooseAliasPrior X l) :
    View (dotLooseAliasWorld K) X arena l := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (show View (dotLooseAliasWorld K) X d.M.world d.x from q).trans (prior_view d)

theorem DotLooseAliasPrior.rebase {X:DotAliasDonor K} {l o:Site} {f:ℕ→ℕ}
    (q:DotLooseAliasPrior X l) (a:Prior l o f) :
    ∃ Y:DotAliasDonor K,DotAliasDonor.Mor X Y f ∧ DotLooseAliasPrior Y o := by
  cases l with
  | start=>exact False.elim q
  | up d=>
    cases o with
    | start=>exact False.elim a
    | up e=>
      obtain ⟨y,m,v⟩:=a
      obtain ⟨z,rel,projection⟩:=(show View (dotLooseAliasWorld K) X d.M.world d.x from q).back m
      exact ⟨z,rel,projection.trans v⟩

theorem DotLooseAliasPrior.substitute {X:DotAliasDonor K} {o:Site} (q:DotLooseAliasPrior X o)
    (f:ℕ→ℕ) (fix:∀ u,u<X.mark.site.h→f u=u) : Prior X.mark.site o f := by
  cases o with
  | start=>exact False.elim q
  | up d=>
    exact prior_substitution (f:=id) (s:=f) (Across.fixed X.mark.site (fun _ _=>rfl))
      ((dot_loose_alias_forget X).trans q) fix

noncomputable def dotLooseAliasDeck (X:DotAliasDonor K) {h b c:ℕ}
    (hh:(dotLooseAliasWorld K).top X<h) (hb:h<b) (bc:b<c) : Deck :=
  ⟨sample dot_loose_alias_per X,[],h,b,c,hh,hb,bc⟩

theorem dot_loose_alias_prior_initial (X:DotAliasDonor K) {h b c:ℕ}
    (hh:(dotLooseAliasWorld K).top X<h) (hb:h<b) (bc:b<c) :
    DotLooseAliasPrior X (.up (dotLooseAliasDeck X hh hb bc)):=visit_view dot_loose_alias_per X []

#print axioms DotLooseAliasPrior.rebase
#print axioms DotLooseAliasPrior.substitute
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
