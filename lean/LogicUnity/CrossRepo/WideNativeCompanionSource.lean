import LogicUnity.CrossRepo.WideNativeCompanionExit
import LogicUnity.CrossRepo.WideNativeCompanionScope

/-! The grammar's oldest companion reads a fixed old
companion row, the entire frozen native archive, and one
first root. No second root belongs to this interval. -/
namespace LogicUnity.CrossRepo.WideNativeCompanionSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeCompanionExit WideNativeCompanionScope
open LogicUnity.CrossRepo.WideNativeWarmReduce WideNativeColdCopy WideNativeX WideNativeEchoComplete
open LogicUnity.CrossRepo.WideNativeTransferReplay WideNativeAlternating WideNativeBottomReturn
open LogicUnity.CrossRepo.WideHeaderRequest WideHeaderTicket WideArchiveStore WideHeadHistory
open LogicUnity.CrossRepo.WideReadChart WideCompletionWord WideXDrain
open LogicUnity.CrossRepo.WideArchive (Slice)

theorem history_hook {Q : Pat} {u v d : ℕ} (H : History Q u v d) :
    ∃ s t p, s<t ∧ t+1<p ∧ p<u ∧ (⟨v+1,[hook s t p u v]⟩ : Slice).Present Q := by
  cases H with
  | native lo uv fst snd =>
    exact ⟨0,1,3,by decide,by decide,lo,snd⟩
  | shifted prev h g pair =>
    exact ⟨_,_,_,prev.addresses.2,by omega,h,(split_pair pair).2⟩

def native_archive {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (i : Args) : Archive C.fixed (cold C N i.1 i.2.1 i.2.2) N.index :=
  (Archive.drain _ _ (initial C N _) i.2.1).cold i.2.2

def rootRow (u v j : ℕ) : Row×ℕ := ([u,v,v+1,j,j+1],2)

theorem first_root {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) :
    (F.older++[rootRow u v F.owner])<+:F.prefixRows.dropLast := by
  rw [XFrame.prefixRows,form,bodyAt_split,←List.append_assoc,List.dropLast_concat]
  have h : mapRow (nativeAt u v F.owner) (nodeRow 0 3)=rootRow u v F.owner := by
    simp [mapRow,nativeAt,nodeRow,rootRow]
  unfold front
  simp only [List.cons_append,List.map_cons,h]
  refine ⟨mapRow (nativeAt u v F.owner) (nodeRow 0 4)::((repeatWord n).map
    (mapRow (nativeAt u v F.owner))++[mapRow (nativeAt u v F.owner) (nodeRow 4 (5+3*n))]),?_⟩
  simp only [List.append_assoc,List.cons_append,List.nil_append]

structure ReadSource {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (i : Args) (Q : Pat) where
  s : ℕ
  t : ℕ
  p : ℕ
  head_order : s<t
  cut_order : t+1<p
  older : p<C.anchor
  archive : Archive C.fixed (cold C N i.1 i.2.1 i.2.2) N.index
  present : (⟨C.site+1,[hook s t p C.anchor C.site]++archive.tape++
    [rootRow C.anchor C.site (cold C N i.1 i.2.1 i.2.2).owner]⟩ : Slice).Present Q

def ReadSource.slice {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) : Slice :=
  ⟨C.site+1,[hook B.s B.t B.p C.anchor C.site]++B.archive.tape++
    [rootRow C.anchor C.site (cold C N i.1 i.2.1 i.2.2).owner]⟩

theorem ReadSource.stop {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) :
    B.slice.stop=(cold C N i.1 i.2.1 i.2.2).owner+1 := by
  have h := (cold C N i.1 i.2.1 i.2.2).owner_at
  rw [B.archive.shape,List.length_append] at h
  have pos := C.fixedAt
  simp only [ReadSource.slice,Slice.stop,List.length_append,List.length_cons,List.length_nil]
  omega

theorem source_exists {P Q : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (i : Args) (R : Returned C N i) (keep : R.prefixRows<+:Q) :
    Nonempty (ReadSource C N i Q) := by
  let F := cold C N i.1 i.2.1 i.2.2
  let K := native_archive C N i
  obtain ⟨s,t,p,st,tp,pu,found⟩ := history_hook C.history
  obtain ⟨U,D,atU,shape⟩ := found
  change U.length+1=C.site+1 at atU
  change C.fixed=U++[hook s t p C.anchor C.site]++D at shape
  have size := C.fixedAt
  rw [shape] at size
  simp only [List.length_append,List.length_singleton] at size
  have empty : D=[] := List.length_eq_zero_iff.mp (by omega)
  have kept : (F.older++[rootRow C.anchor C.site F.owner])<+:Q := by
    have f := first_root F (cold_eq C N i)
    have pos : 0<N.index := by obtain ⟨r,eq⟩ := N.oddIndex; omega
    have pre : F.prefixRows.dropLast<+:preRows F N.index := by
      unfold preRows
      rw [corrected_drop F pos]
      exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)
    exact f.trans (pre.trans (R.retained.trans keep))
  have exactInput : F.older++[rootRow C.anchor C.site F.owner]=
      U++([hook s t p C.anchor C.site]++K.tape++[rootRow C.anchor C.site F.owner]) := by
    let W := K.tape
    change F.older++[rootRow C.anchor C.site F.owner]=
      U++([hook s t p C.anchor C.site]++W++[rootRow C.anchor C.site F.owner])
    have old : F.older=C.fixed++W := K.shape
    rw [old,shape,empty]
    simp only [List.append_nil,List.append_assoc]
  refine ⟨⟨s,t,p,st,tp,pu,K,?_⟩⟩
  obtain ⟨tail,h⟩ := kept
  exact ⟨U,tail,atU,by rw [←h,exactInput,List.append_assoc]⟩

theorem names_bound {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) :
    ∀ r∈B.slice.rows,∀ x∈r.1,
      x≤B.slice.stop ∧ (x<C.anchor ∨ x=C.anchor ∨ x=C.site ∨ C.site+1≤x) := by
  intro r hr x hx
  have order := C.siteAbove
  have far := (cold C N i.1 i.2.1 i.2.2).owner_lo
  rw [B.stop]
  simp only [ReadSource.slice,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|tape)|rfl
  · have s := B.head_order
    have t := B.cut_order
    have p := B.older
    simp only [hook,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · have le := B.archive.bounded r tape x hx
    have h := B.archive.named r tape x hx
    omega
  · simp only [rootRow,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

theorem guarded {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) :
    ∀ r∈B.slice.rows,suitable r.1=true → ∃ j l : ℕ,r=([C.anchor,C.site,C.site+1,j,l],2) := by
  intro r hr fit
  simp only [ReadSource.slice,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|tape)|rfl
  · simp [hook,suitable] at fit
  · exact B.archive.guarded r tape fit
  · exact ⟨_,_,rfl⟩

end LogicUnity.CrossRepo.WideNativeCompanionSource

#print axioms LogicUnity.CrossRepo.WideNativeCompanionSource.source_exists
