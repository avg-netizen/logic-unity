import LogicUnity.CrossRepo.WideStoreMachine

/-! Identify the last remaining native terminal as one
specific low read. Its source is fixed by the original
finite prefix, even after later target reheadings. -/
namespace LogicUnity.CrossRepo.WideNativeRequest

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideReadChart WideBareRibbon WideWarmReread WideArchiveMap
open LogicUnity.CrossRepo.WideArchiveStore WideBandOrigin WideCompletionRibbon WideStoreMachine
open LogicUnity.CrossRepo.WideHeadHistory WideArchive WideWarmExit

theorem native_rows {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    C.band.rows=[evenRow [3,N.left] C.u C.v 2] := by
  let D := N.prefixRows++[evenRow [3,N.left] C.u C.v 0,evenRow [3,N.left] C.u C.v 1]
  have place : D.length+1=C.v+2 := by
    have atV := N.atV
    simp [D]
    omega
  have content : C.source=D++[evenRow [3,N.left] C.u C.v 2] := by
    apply N.shape.trans
    simp [D,evenRows,List.range_succ,List.append_assoc]
  exact (payload_of_shape C.band place content).2

theorem native_map {P : Pat} (C : Chart P) (b : ℕ) (lo : b<C.u) :
    mapRow (ribbonMap C.u C.v C.parent C.anchor C.site) (evenRow [3,b] C.u C.v 2)=
      evenRow [3,b] C.anchor C.site 2 := by
  let f := ribbonMap C.u C.v C.parent C.anchor C.site
  have M : HeadMap f C.u C.v (C.v+2) C.anchor C.site (C.site+2+((C.v+2)-(C.v+2))) :=
    ribbon_map C.order C.above C.gap C.siteAbove le_rfl
  have f3 : f (C.v+3)=C.site+3 := by
    simpa [show C.v+2+1=C.v+3 by omega,show C.site+2+1=C.site+3 by omega] using M.band 1
  have large := C.pos
  change mapRow f (evenRow [3,b] C.u C.v 2)=_
  simp [evenRow,WideCompletionRibbon.head,mapRow,List.range',M.fixed 0 (by omega),
    M.fixed 1 (by omega),M.fixed 2 (by omega),M.fixed 3 large,M.fixed b lo,
    M.atU,M.atV,M.atV1,M.atV2,f3,Nat.add_assoc]

def call {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) : Pat :=
  C.fixed++[evenRow [3,N.left] C.anchor C.site 2]

theorem native_call {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    C.read=call C N := by
  unfold Chart.read call
  rw [native_rows C N,List.map_singleton,native_map C N.left N.below]

theorem native_rank {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    {α : Ordinal.{0}} : HasRankRaw P α ↔ HasRankRaw (call C N) α := by
  rw [←native_call]
  exact C.exactRank α

theorem one_pred {P : Pat} {r : Row×ℕ} {i : ℕ}
    (h : (⟨i,[r]⟩ : Slice).Present P) :
    completionPredecessor P i=fromEnd r.1 3 := by
  obtain ⟨A,B,addr,shape⟩ := h
  change A.length+1=i at addr
  change P=A++[r]++B at shape
  unfold completionPredecessor
  rw [shape,List.append_assoc,List.getD_append_right _ _ _ _ (by omega)]
  rw [show i-1-A.length=0 by omega]
  rfl

theorem head_pred {Q : Pat} {a c d : ℕ} (H : History Q a c d) :
    completionPredecessor Q (c+1)=c := by
  cases H with
  | native lo uv first last =>
    rw [one_pred last]
    rfl
  | shifted old lo hi pair =>
    rw [one_pred (split_pair pair).2]
    rfl

end LogicUnity.CrossRepo.WideNativeRequest

#print axioms LogicUnity.CrossRepo.WideNativeRequest.native_rank
#print axioms LogicUnity.CrossRepo.WideNativeRequest.head_pred
