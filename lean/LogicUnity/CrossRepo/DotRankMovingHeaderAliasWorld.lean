import LogicUnity.CrossRepo.DotRankMovingHeaderMacroClass

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

/-- One certified macro of an arbitrary class is saved with its
actual source interval. Width is not used to determine its class. -/
structure DotAliasDonor (K:DotMacroClass) where
  mark : StackMark
  newer : List ℕ
  stop : ℕ
  source : ℕ
  older : List ℕ
  tile : Row×ℕ
  shape : mark.aims=newer++stop::source::older
  length : source+1=stop
  mode : K.mode mark.site older source tile
  support : ∀ u∈tile.1,u ≤ stop ∧ (u < mark.site.h ∨ u∈columnNames mark.site older ∨ source ≤ u)

namespace DotAliasDonor
variable {K:DotMacroClass}

def real (x:DotAliasDonor K) (P:Pat) : Prop :=
  x.mark.rootReal P ∧ ∃ U,U.length+1=x.source ∧ U++[x.tile]<+:P

structure Mor (x y:DotAliasDonor K) (f:ℕ → ℕ) : Prop where
  stack : StackMap x.mark y.mark f
  src : f x.source=y.source
  dst : f x.stop=y.stop
  older : x.older.map f=y.older
  image : mapRow f x.tile=y.tile

theorem src_mem (x:DotAliasDonor K) : x.source∈x.mark.aims:=by simp [x.shape]
theorem dst_mem (x:DotAliasDonor K) : x.stop∈x.mark.aims:=by simp [x.shape]
theorem older_mem (x:DotAliasDonor K) {a:ℕ} (h:a∈x.older) : a∈x.mark.aims:=by simp [x.shape,h]

theorem Mor.comp {x y z:DotAliasDonor K} {f g:ℕ → ℕ} (a:Mor x y f) (b:Mor y z g) :
    Mor x z (g∘f) := by
  refine ⟨a.stack.comp b.stack,by simp [a.src,b.src],by simp [a.dst,b.dst],
    by rw [←List.map_map,a.older,b.older],?_⟩
  rw [←b.image,←a.image]
  simp [mapRow,List.map_map]

end DotAliasDonor

def dotAliasWorld (K:DotMacroClass) : World where
  Ctx := DotAliasDonor K
  top x := rootStackWorld.top x.mark
  real := DotAliasDonor.real
  mor := DotAliasDonor.Mor
  high x := rootStackWorld.high x.mark
  fix := by
    intro x f same
    change DotAliasDonor.Mor x x f
    refine ⟨rootStackWorld.fix same,same _ (x.mark.mem_bound x.src_mem),
      same _ (x.mark.mem_bound x.dst_mem),?_,?_⟩
    · conv_rhs=>rw [←List.map_id x.older]
      exact List.map_congr_left fun u hu=>same _ (x.mark.mem_bound (x.older_mem hu))
    · have equal:x.tile.1.map f=x.tile.1:=
        (List.map_congr_left (g:=id) fun u hu=>same _ ((x.support u hu).1.trans (x.mark.mem_bound x.dst_mem))).trans (List.map_id _)
      exact Prod.ext equal rfl
  comp := DotAliasDonor.Mor.comp

variable {K:DotMacroClass}

theorem dot_alias_per : Persistent (dotAliasWorld K) := by
  rintro x P Q ⟨r,U,atU,pre⟩ pr
  exact ⟨root_stack_per _ _ _ r pr,U,atU,pre.trans pr⟩

theorem dot_alias_forget (x:DotAliasDonor K) : View rootStackWorld x.mark (dotAliasWorld K) x := by
  refine ⟨fun l y=>l=y.mark,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl
    exact le_rfl
  · rintro _ y _ rfl real
    exact real.1
  · rintro _ _ y _ rfl m
    exact ⟨y.mark,m.stack,rfl⟩

def DotAliasPrior (X:DotAliasDonor K) : Site → Prop
  | .start=>False
  | .up d=>View (dotAliasWorld K) X d.M.world d.x

theorem DotAliasPrior.front {X:DotAliasDonor K} {l:Site} (q:DotAliasPrior X l) :
    (dotAliasWorld K).top X < l.h := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (View.size q).trans_lt d.hh

theorem DotAliasPrior.real {X:DotAliasDonor K} {l:Site} (q:DotAliasPrior X l) :
    View (dotAliasWorld K) X arena l := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (show View (dotAliasWorld K) X d.M.world d.x from q).trans (prior_view d)

theorem DotAliasPrior.rebase {X:DotAliasDonor K} {l o:Site} {f:ℕ → ℕ}
    (q:DotAliasPrior X l) (a:Prior l o f) :
    ∃ Y:DotAliasDonor K,DotAliasDonor.Mor X Y f ∧ DotAliasPrior Y o := by
  cases l with
  | start=>exact False.elim q
  | up d=>
    cases o with
    | start=>exact False.elim a
    | up e=>
      obtain ⟨y,m,v⟩:=a
      obtain ⟨z,rel,projection⟩:=(show View (dotAliasWorld K) X d.M.world d.x from q).back m
      exact ⟨z,rel,projection.trans v⟩

theorem DotAliasPrior.substitute {X:DotAliasDonor K} {o:Site} (q:DotAliasPrior X o)
    (f:ℕ → ℕ) (fix:∀ u,u < X.mark.site.h → f u=u) : Prior X.mark.site o f := by
  cases o with
  | start=>exact False.elim q
  | up d=>
    exact prior_substitution (f:=id) (s:=f) (Across.fixed X.mark.site (fun _ _=>rfl))
      (((root_stack_forget X.mark).trans (dot_alias_forget X)).trans q) fix

noncomputable def dotAliasDeck (X:DotAliasDonor K) {h b c:ℕ}
    (hh:(dotAliasWorld K).top X < h) (hb:h < b) (bc:b < c) : Deck :=
  ⟨sample dot_alias_per X,[],h,b,c,hh,hb,bc⟩

theorem dot_alias_prior_initial (X:DotAliasDonor K) {h b c:ℕ}
    (hh:(dotAliasWorld K).top X < h) (hb:h < b) (bc:b < c) :
    DotAliasPrior X (.up (dotAliasDeck X hh hb bc)):=visit_view dot_alias_per X []

#print axioms dot_alias_per
#print axioms DotAliasPrior.rebase
#print axioms DotAliasPrior.substitute
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
