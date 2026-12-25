import LogicUnity.CrossRepo.DotRankMovingHeaderMacroClass

/-! A relative pair can itself be a finite macro read. Its four
external recipient roles are fixed, and the semantic result is the
actual literal pair in that same history, not an independent rank
assertion about the marked row. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

structure DotPairClass where
  mode : Site → ℕ → ℕ → ℕ → (Row×ℕ) → Prop
  rebase : ∀ {l o:Site} {b i a:ℕ} {f:ℕ → ℕ} {r:Row×ℕ},
    mode l b i a r → Prior l o f → f l.h=o.h → f l.b=o.b → Tail a f → mode o (f b) (f i) (f a) (mapRow f r)
  support : ∀ {l:Site} {b i a:ℕ} {r:Row×ℕ},
    mode l b i a r → l.c ≤ b → b < i → i < a → ∀ u∈r.1, u ≤ a+1 ∧ (u < l.h ∨ u=l.h ∨ u=l.b ∨ u=b ∨ u=i ∨ a ≤ u)
  even : ∀ {l:Site} {b i a:ℕ} {r:Row×ℕ},mode l b i a r → suitable r.1=false
  read : ∀ {l:Site} {b i a:ℕ} {r:Row×ℕ} {V P:Pat},
    mode l b i a r → l.c ≤ b → b < i → i < a → l.real V → V<+:P → P.length+1=a → Valid (P++[r]) → Stable (P++[r]) → r=Stages.pair b i a ∨ Branch (P++[r]) (fun _=>P++[Stages.pair b i a])

def dotLiteralPairClass : DotPairClass where
  mode := fun _ b i a r=>r=Stages.pair b i a
  rebase := by
    intro l o b i a f r q _ _ _ t
    obtain rfl:=q
    simp [Stages.pair,mapRow,t.add]
  support := by
    intro l b i a r mode cb bi ia u mu
    obtain rfl:=mode
    simp [Stages.pair] at mu
    rcases mu with rfl|rfl|rfl|rfl <;> constructor <;> omega
  even := by
    intro l b i a r q
    obtain rfl:=q
    simp [Stages.pair,suitable]
  read := by intro l b i a r V P h;exact fun _ _ _ _ _ _ _ _=>.inl h

structure DotPairDonor (K:DotPairClass) where
  site : Site
  base : ℕ
  root : ℕ
  source : ℕ
  tile : Row×ℕ
  cb : site.c ≤ base
  bi : base < root
  ia : root < source
  mode : K.mode site base root source tile

namespace DotPairDonor
variable {K:DotPairClass}

def real (X:DotPairDonor K) (P:Pat) : Prop :=
  ∃ V U,X.site.real V ∧ V<+:U ∧ U.length+1=X.source ∧ U++[X.tile]<+:P

structure Mor (X Y:DotPairDonor K) (f:ℕ → ℕ) : Prop where
  site : Across X.site Y.site f
  base : f X.base=Y.base
  root : f X.root=Y.root
  source : f X.source=Y.source
  next : f (X.source+1)=Y.source+1
  image : mapRow f X.tile=Y.tile

theorem Mor.comp {X Y Z:DotPairDonor K} {f g:ℕ → ℕ} (a:Mor X Y f) (b:Mor Y Z g) :
    Mor X Z (g∘f) := by
  refine ⟨a.site.comp b.site,by simp [a.base,b.base],by simp [a.root,b.root],
    by simp [a.source,b.source],by simp [a.next,b.next],?_⟩
  rw [←b.image,←a.image]
  simp [mapRow,List.map_map]

end DotPairDonor

def dotPairWorld (K:DotPairClass) : World where
  Ctx:=DotPairDonor K
  top X:=X.source+1
  real:=DotPairDonor.real
  mor:=DotPairDonor.Mor
  high X:=by have :=X.site.ord.2.2;have :=X.cb;have :=X.bi;have :=X.ia;omega
  fix:=by
    intro X f same
    change DotPairDonor.Mor X X f
    have oo:=X.site.ord
    have :=X.cb
    have :=X.bi
    have :=X.ia
    refine ⟨Across.fixed X.site (fun u hu=>same u (by omega)),
      same _ (by omega),same _ (by omega),same _ (by omega),same _ le_rfl,?_⟩
    have support:=K.support X.mode X.cb X.bi X.ia
    have e:X.tile.1.map f=X.tile.1:=
      (List.map_congr_left (g:=id) (fun u mu=>same _ (support u mu).1)).trans (List.map_id _)
    exact Prod.ext e rfl
  comp:=DotPairDonor.Mor.comp

variable {K:DotPairClass}

theorem dot_pair_per : Persistent (dotPairWorld K) := by
  rintro X P Q ⟨V,U,r,pin,atU,pre⟩ pr
  exact ⟨V,U,r,pin,atU,pre.trans pr⟩

theorem dot_pair_forget (X:DotPairDonor K) : View arena X.site (dotPairWorld K) X := by
  refine ⟨fun l y=>l=y.site,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl
    have :=y.cb;have :=y.bi;have :=y.ia;change y.site.c ≤ y.source+1;omega
  · rintro _ y _ rfl ⟨V,U,r,pin,atU,pre⟩
    exact arena_per _ _ _ r (pin.trans ((List.prefix_append ..).trans pre))
  · rintro _ _ y _ rfl m
    exact ⟨y.site,m.site,rfl⟩

def DotPairPrior (X:DotPairDonor K) : Site → Prop
  | .start=>False
  | .up d=>View (dotPairWorld K) X d.M.world d.x

theorem DotPairPrior.front {X:DotPairDonor K} {l:Site} (q:DotPairPrior X l) :
    (dotPairWorld K).top X < l.h := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (View.size q).trans_lt d.hh

theorem DotPairPrior.real {X:DotPairDonor K} {l:Site} (q:DotPairPrior X l) :
    View (dotPairWorld K) X arena l := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (show View (dotPairWorld K) X d.M.world d.x from q).trans (prior_view d)

theorem DotPairPrior.rebase {X:DotPairDonor K} {l o:Site} {f:ℕ → ℕ}
    (q:DotPairPrior X l) (a:Prior l o f) :
    ∃ Y:DotPairDonor K,DotPairDonor.Mor X Y f ∧ DotPairPrior Y o := by
  cases l with
  | start=>exact False.elim q
  | up d=>
    cases o with
    | start=>exact False.elim a
    | up e=>
      obtain ⟨y,m,v⟩:=a
      obtain ⟨z,rel,projection⟩:=(show View (dotPairWorld K) X d.M.world d.x from q).back m
      exact ⟨z,rel,projection.trans v⟩

theorem DotPairPrior.substitute {X:DotPairDonor K} {o:Site} (q:DotPairPrior X o)
    (f:ℕ → ℕ) (fix:∀ u,u < X.site.h → f u=u) : Prior X.site o f := by
  cases o with
  | start=>exact False.elim q
  | up d=>
    exact prior_substitution (f:=id) (s:=f) (Across.fixed X.site (fun _ _=>rfl))
      ((dot_pair_forget X).trans q) fix

noncomputable def dotPairDeck (X:DotPairDonor K) {h b c:ℕ}
    (hh:(dotPairWorld K).top X < h) (hb:h < b) (bc:b < c) : Deck :=
  ⟨sample dot_pair_per X,[],h,b,c,hh,hb,bc⟩

theorem dot_pair_prior_initial (X:DotPairDonor K) {h b c:ℕ}
    (hh:(dotPairWorld K).top X < h) (hb:h < b) (bc:b < c) :
    DotPairPrior X (.up (dotPairDeck X hh hb bc)):=visit_view dot_pair_per X []

#print axioms dotLiteralPairClass
#print axioms dot_pair_per
#print axioms DotPairPrior.rebase
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
