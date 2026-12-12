import LogicUnity.CrossRepo.WideLinkedPacked
import LogicUnity.CrossRepo.WideBandOrigin
import LogicUnity.CrossRepo.RawLiteralReach

/-! A read context has an actual stable target head and
a retained source. Following a seed moves its source
backward without changing either the target history or
the literal ordinal rank. -/
namespace LogicUnity.CrossRepo.WideReadChart

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideRibbonSeedLink WideRibbonPrefix
open LogicUnity.CrossRepo.WideRibbonSeedLink WideBandOrigin WideLinkedPacked WideArchiveMap
open LogicUnity.CrossRepo.WideWarmRibbon WideCompletionWord WideHeadCompletion WideHeadHistory
open LogicUnity.CrossRepo.WideNormalizationTrace RawLiteralReach

structure Chart (P : Pat) where
  fixed : Pat
  source : Pat
  u : ℕ
  v : ℕ
  parent : ℕ
  anchor : ℕ
  site : ℕ
  pos : 3<u
  order : u<v
  above : v+2<parent
  gap : parent<anchor
  siteAbove : anchor<site
  band : Band source u v parent
  kept : source<+:fixed
  fixedAt : fixed.length+1=site+2
  stable : Stable fixed
  depth : ℕ
  history : History fixed anchor site depth
  exactRank : ∀ α : Ordinal.{0},HasRankRaw P α ↔
    HasRankRaw (fixed++band.rows.map (mapRow (ribbonMap u v parent anchor site))) α
  reaches : Reaches P (fixed++band.rows.map (mapRow (ribbonMap u v parent anchor site)))

def Chart.read {P : Pat} (C : Chart P) : Pat :=
  C.fixed++C.band.rows.map (mapRow (ribbonMap C.u C.v C.parent C.anchor C.site))

def ofHead {P : Pat} (H : HeadExit P) : Chart P where
  fixed := WideWarmReread.HeadExit.fixedPrefix H
  source := H.earlier
  u := H.u
  v := H.v
  parent := H.parent
  anchor := H.anchor
  site := H.site
  pos := H.positive
  order := H.order
  above := H.parentAbove
  gap := H.beforeAnchor
  siteAbove := H.beforeSite
  band := H.band
  kept := H.retained.trans (List.prefix_append ..)
  fixedAt := fixed_at H
  stable := stable_even_suffix H.stable (evens_unsuitable [H.u,H.v,H.v+1] [H.v+2] H.anchor H.site rfl)
  depth := H.depth+1
  history := target_history
  exactRank := fun _=>H.rank_iff
  reaches := replay_reaches H.replay

theorem Chart.seed_map {P : Pat} (C : Chart P) (O : Origin C.band) :
    mapRow (ribbonMap C.u C.v C.parent C.anchor C.site)
      (evenHead [O.oldU,O.oldV,O.oldV+1] [O.oldV+2,O.oldParent] C.u C.v 2)=
    evenHead [O.oldU,O.oldV,O.oldV+1] [O.oldV+2,O.oldParent] C.anchor C.site 2 := by
  let f := ribbonMap C.u C.v C.parent C.anchor C.site
  have M : HeadMap f C.u C.v (C.v+2) C.anchor C.site (C.site+2+((C.v+2)-(C.v+2))) :=
    ribbon_map C.order C.above C.gap C.siteAbove le_rfl
  have hi := O.gap
  have old (x : ℕ) (low : x≤O.oldParent) : f x=x := M.fixed x (low.trans_lt hi)
  have third : f (C.v+3)=C.site+3 := by
    simpa [show C.v+2+1=C.v+3 by omega,show C.site+2+1=C.site+3 by omega] using M.band 1
  have ord := O.order
  have above := O.oldAbove
  change mapRow f (evenHead [O.oldU,O.oldV,O.oldV+1] [O.oldV+2,O.oldParent] C.u C.v 2)=_
  simp [evenHead,mapRow,List.range',old O.oldU (by omega),old O.oldV (by omega),
    old (O.oldV+1) (by omega),old (O.oldV+2) (by omega),old O.oldParent le_rfl,
    M.atU,M.atV,M.atV1,M.atV2,third,Nat.add_assoc]

def Chart.follow {P : Pat} (C : Chart P) (O : Origin C.band) (single : C.band.rows.length=1) :
    Chart P := by
  have pre : C.band.earlier<+:C.source := ⟨C.band.rows,C.band.shape.symm⟩
  have retained := O.present.trans (pre.trans C.kept)
  have gap : O.oldParent<C.anchor := O.gap.trans (by
    have := C.order
    have := C.above
    have := C.gap
    omega)
  have shape : C.read=C.fixed++[evenHead [O.oldU,O.oldV,O.oldV+1]
      [O.oldV+2,O.oldParent] C.anchor C.site 2] := by
    obtain ⟨q,e⟩ := List.length_eq_one_iff.mp single
    have head := O.seed
    rw [e,List.head?_singleton,Option.some.injEq] at head
    rw [Chart.read,e,head,List.map_singleton,C.seed_map O]
  have step := read_request O.earlierBand retained O.positive O.order O.oldAbove gap
    C.siteAbove C.fixedAt C.stable
  refine ⟨C.fixed,O.source,O.oldU,O.oldV,O.oldParent,C.anchor,C.site,
    O.positive,O.order,O.oldAbove,gap,C.siteAbove,O.earlierBand,retained,C.fixedAt,C.stable,
    C.depth,C.history,?_,?_⟩
  · intro α
    exact (C.exactRank α).trans ((shape.symm ▸ step).rank_iff)
  · exact C.reaches.trans (replay_reaches (shape.symm ▸ step))

theorem Chart.follow_fixed {P : Pat} (C : Chart P) (O : Origin C.band)
    (single : C.band.rows.length=1) :
    (C.follow O single).fixed=C.fixed ∧ (C.follow O single).depth=C.depth ∧
    (C.follow O single).source=O.source := ⟨rfl,rfl,rfl⟩

end LogicUnity.CrossRepo.WideReadChart

#print axioms LogicUnity.CrossRepo.WideReadChart.Chart.follow
#print axioms LogicUnity.CrossRepo.WideReadChart.Chart.follow_fixed
