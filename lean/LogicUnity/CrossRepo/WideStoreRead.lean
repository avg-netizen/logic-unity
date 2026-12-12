import LogicUnity.CrossRepo.WideReadCut
import LogicUnity.CrossRepo.WideStoreCoherence

/-! Relocating a full typed store preserves its logical
archive tape and link count. A native leaf is an exit,
not a new packed store. -/
namespace LogicUnity.CrossRepo.WideReadChart

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideBareRibbon WideWarmReread WideBandOrigin
open LogicUnity.CrossRepo.WideArchiveFrame WideArchiveStore WideXDrain

theorem Chart.cut_irrel {P U : Pat} (C : Chart P) {q : ℕ} (B D : Band U C.u C.v q) :
    C.cut B=C.cut D := by
  have e : B.rows=D.rows := by simpa using compare_bands (W:=[]) B D (by simp)
  simp [Chart.cut,e]

structure CellImage {P U : Pat} {q k d : ℕ} (C : Chart P) (B : Band U C.u C.v q)
    (T : WideArchiveFrame.Cell U C.u C.v q k d) where
  cell : WideArchiveFrame.Cell (C.cut B) C.anchor C.site (C.offset q) k C.depth
  atPrefix : cell.frame.older=C.cut T.priorBand
  atOwner : cell.frame.owner=C.offset T.frame.owner
  tag : WideArchiveStore.Cell.tag cell=WideArchiveStore.Cell.tag T

def Chart.mapCell {P U : Pat} (C : Chart P) {q k d : ℕ} (B : Band U C.u C.v q)
    (T : WideArchiveFrame.Cell U C.u C.v q k d) (pre : U<+:C.source) (hi : q<C.anchor) :
    CellImage C B T := by
  let F := C.mapFrame T pre hi
  have earlier := T.earlierOwner
  have gap : F.frame.owner<C.offset q := by
    rw [F.atOwner]
    unfold Chart.offset
    have := T.packed.before
    omega
  let old := C.cutBand T.priorBand T.packed.before (T.earlierOwner.trans hi)
  let new := Eq.mp (congrArg₂ (fun S p=>Band S C.anchor C.site p) F.atPrefix.symm F.atOwner.symm) old
  have shape : C.cut B=F.frame.older++F.frame.band := by
    rw [C.cut_eq B T.priorBand T.split,F.atPrefix,F.shape]
  let K : WideArchiveFrame.Cell (C.cut B) C.anchor C.site (C.offset q) k C.depth :=
    ⟨F.s,F.t,T.n,F.prior,F.frame,gap,new,F.packing,shape⟩
  refine ⟨K,F.atPrefix,F.atOwner,?_⟩
  change (⟨F.packing.word,if T.n=0 then .warmArchive else .xArchive T.n⟩ : WideArchiveBudget.Cell)=
    ⟨T.packed.word,if T.n=0 then .warmArchive else .xArchive T.n⟩
  rw [F.sameWord]

theorem cast_linked {k : ℕ} {P Q : Pat} {u v p q d : ℕ} (D : Store k P u v p d) (h : P=Q) (e : p=q) :
    Store.linked (Eq.mp (congrArg₂ (fun S a=>Store k S u v a d) h e) D) ↔ D.linked := by
  cases h
  cases e
  rfl

theorem cast_links {k : ℕ} {P Q : Pat} {u v p q d : ℕ} (D : Store k P u v p d) (h : P=Q) (e : p=q) :
    (Eq.mp (congrArg₂ (fun S a=>Store k S u v a d) h e) D).links=D.links := by
  cases h
  cases e
  rfl

theorem Chart.mapStore {P : Pat} (C : Chart P) {k : ℕ} :
    ∀ {U q d} (D : Store k U C.u C.v q d), D.linked → U<+:C.source → q<C.anchor →
      ∃ N : Store k (C.cut D.band) C.anchor C.site (C.offset q) C.depth,
        N.linked ∧ N.tokens=D.tokens ∧ N.links=D.links ∧ (D.good → N.good)
  | _,_,_,.native _ _,linked,_,_ => False.elim linked
  | U,q,d,.seed B O single older,_,pre,hi => by
    have bottom : C.v+2<q := by have e := B.endAt; omega
    let band := C.cutBand B bottom hi
    let linkedO := C.cutOrigin O pre bottom hi
    have size : band.rows.length=1 := by
      rw [(C.cutPayload B bottom hi).2,List.length_map,single]
    let N : Store k (C.cut B) C.anchor C.site (C.offset q) C.depth := .seed band linkedO size older
    exact ⟨N,trivial,rfl,rfl,fun h=>h⟩
  | U,q,d,.cell B T prior,linked,pre,hi => by
    have p0 : T.frame.older<+:U := ⟨T.frame.band,T.split.symm⟩
    obtain ⟨Q,linkedQ,tokens,links,good⟩ := Chart.mapStore C prior linked (p0.trans pre) (T.earlierOwner.trans hi)
    let I := C.mapCell B T pre hi
    have patch : C.cut prior.band=I.cell.frame.older :=
      (C.cut_irrel prior.band T.priorBand).trans I.atPrefix.symm
    have bound : C.offset T.frame.owner=I.cell.frame.owner := I.atOwner.symm
    let V := Eq.mp (congrArg₂ (fun S a=>Store k S C.anchor C.site a C.depth) patch bound) Q
    have lo : C.v+2<q := T.packed.before.trans T.earlierOwner
    let N : Store k (C.cut B) C.anchor C.site (C.offset q) C.depth := .cell (C.cutBand B lo hi) I.cell V
    refine ⟨N,(cast_linked Q patch bound).mpr linkedQ,?_,?_,?_⟩
    · change V.tokens++[WideArchiveStore.Cell.tag I.cell]=prior.tokens++[WideArchiveStore.Cell.tag T]
      rw [I.tag]
      exact congrArg (·++[WideArchiveStore.Cell.tag T]) ((Store.tokens_cast Q patch bound).trans tokens)
    · exact (cast_links Q patch bound).trans links
    · intro complete
      refine ⟨(Store.good_cast Q patch bound).mpr (good complete.1),
        (cast_linked Q patch bound).mpr linkedQ,?_⟩
      intro em
      exact complete.2.2 ((congrArg WideArchiveBudget.Cell.word I.tag).symm.trans em)

end LogicUnity.CrossRepo.WideReadChart

#print axioms LogicUnity.CrossRepo.WideReadChart.Chart.mapCell
#print axioms LogicUnity.CrossRepo.WideReadChart.Chart.mapStore
