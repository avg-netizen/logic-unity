import LogicUnity.CrossRepo.WideRibbonPrefix

/-! The seed of a band can itself be a ribbon to a
previous band. Its caller does not need to be immediately
preceded by the two even rows of that earlier reader. -/
namespace LogicUnity.CrossRepo.WideRibbonSeedLink

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideRibbonPrefix WideWarmReread
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideWarmPair WideWarmTall
open LogicUnity.CrossRepo.WideHeadCompletion WideCompletionWord WideArchiveMap WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmBottomSource (NamedAt)
open LogicUnity.CrossRepo.WideArchive (Slice)

theorem read_request {U Q : Pat} {u v p a c : ℕ} (B : Band U u v p)
    (earlier : U<+:Q) (pos : 3<u) (uv : u<v) (vp : v+2<p)
    (pa : p<a) (ac : a<c) (atQ : Q.length+1=c+2) (stable : Stable Q) :
    Replay 1 (Q++[evenHead [u,v,v+1] [v+2,p] a c 2])
      (Q++B.rows.map (mapRow (ribbonMap u v p a c))) := by
  let S : Slice := ⟨v+2,B.rows⟩
  have read : S.Present U := ⟨B.earlier,[],B.beginAt,by simp [S,B.shape]⟩
  have lo : S.start=fromEnd (tall u v [v+2,p] a c 1) (step [v+2,p]+2) :=
    (ribbon_lo u v p a c).symm
  have hi : S.stop=fromEnd (tall u v [v+2,p] a c 1) (step [v+2,p]+1) :=
    B.endAt.trans (ribbon_hi u v p a c).symm
  have large : Q.length≠1 := by omega
  have bounds : ∀ r∈S.rows,∀ x∈r.1,x≤S.stop ∧
      (u≤x → x<S.start → x∈tall u v [v+2,p] a c 1) := by
    intro r hr x hx
    obtain ⟨named,upper⟩ := B.entries r hr x hx
    have stop : S.stop=p := B.endAt
    refine ⟨by rw [stop]; exact upper,fun h lt=>?_⟩
    change x<v+2 at lt
    unfold NamedAt at named
    have alternatives : x=u ∨ x=v ∨ x=v+1 := by omega
    simp only [tall,head,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
    tauto
  have ordered := ribbon_order uv vp pa ac
  have expected := tall_slice_copied Q S u v [v+2,p] a c 1 (by decide) ordered
    (read.extend earlier) lo hi large bounds
  have stepM := tall_slice_M Q S u v [v+2,p] a c 1 (by decide) ordered
    (read.extend earlier) lo hi large bounds stable (B.local_map pos uv vp pa ac atQ)
  have cM := case_of_copy large expected
    (by simp [tallRequest,tall_length,step]) (by simp [tallRequest,tall_length,step])
  exact Replay.transient cM stepM (.done _)

structure SeedLink {P : Pat} (H : HeadExit P) where
  source : Pat
  u : ℕ
  v : ℕ
  parent : ℕ
  pAbove : v+2<parent
  pos : 3<u
  order : u<v
  earlier : parent<H.u
  band : Band source u v parent
  present : source<+:H.swept
  sole : H.band.rows=[evenHead [u,v,v+1] [v+2,parent] H.u H.v 2]

theorem mapped_seed {P : Pat} (H : HeadExit P) {u v p : ℕ} (uv : u<v)
    (vp : v+2<p) (old : p<H.u) :
    mapRow (ribbonMap H.u H.v H.parent H.anchor H.site)
      (evenHead [u,v,v+1] [v+2,p] H.u H.v 2)=
      evenHead [u,v,v+1] [v+2,p] H.anchor H.site 2 := by
  let f := ribbonMap H.u H.v H.parent H.anchor H.site
  have hom : HeadMap f H.u H.v (H.v+2) H.anchor H.site (H.site+2+((H.v+2)-(H.v+2))) :=
    ribbon_map H.order H.parentAbove H.beforeAnchor H.beforeSite le_rfl
  have a3 : f (H.v+3)=H.site+3 := by
    simpa [show H.v+2+1=H.v+3 by omega,show H.site+2+1=H.site+3 by omega] using hom.band 1
  have atU := hom.atU
  have atV := hom.atV
  have atV1 := hom.atV1
  have atV2 := hom.atV2
  have earlier (x : ℕ) (h : x≤p) : f x=x := hom.fixed x (h.trans_lt old)
  change mapRow f (evenHead [u,v,v+1] [v+2,p] H.u H.v 2)=_
  simp [evenHead,mapRow,List.range',earlier u (by omega),earlier v (by omega),
    earlier (v+1) (by omega),earlier (v+2) (by omega),earlier p le_rfl,atU,atV,atV1,atV2,a3,
    Nat.add_assoc]

def SeedLink.reread {P : Pat} {H : HeadExit P} (S : SeedLink H) : Pat :=
  HeadExit.fixedPrefix H++S.band.rows.map (mapRow (ribbonMap S.u S.v S.parent H.anchor H.site))

theorem SeedLink.replay {P : Pat} {H : HeadExit P} (S : SeedLink H) :
    Replay 2 P S.reread := by
  let Q := HeadExit.fixedPrefix H
  have shaped : H.read=Q++[evenHead [S.u,S.v,S.v+1] [S.v+2,S.parent] H.anchor H.site 2] := by
    change Q++H.band.rows.map _=_
    rw [S.sole,List.map_singleton,mapped_seed H S.order S.pAbove S.earlier]
  have scale : S.parent<H.anchor :=
    S.earlier.trans (by have := H.order; have := H.parentAbove; have := H.beforeAnchor; omega)
  have stable : Stable Q :=
    stable_even_suffix H.stable (evens_unsuitable [H.u,H.v,H.v+1] [H.v+2] H.anchor H.site rfl)
  have next := read_request S.band (S.present.trans (List.prefix_append H.swept _))
    S.pos S.order S.pAbove scale H.beforeSite (fixed_at H) stable
  exact H.replay.append (shaped.symm ▸ next)

theorem SeedLink.rank_iff {P : Pat} {H : HeadExit P} (S : SeedLink H) {α : Ordinal.{0}} :
    HasRankRaw P α ↔ HasRankRaw S.reread α := S.replay.rank_iff

end LogicUnity.CrossRepo.WideRibbonSeedLink

#print axioms LogicUnity.CrossRepo.WideRibbonSeedLink.read_request
#print axioms LogicUnity.CrossRepo.WideRibbonSeedLink.SeedLink.rank_iff
