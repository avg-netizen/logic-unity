import LogicUnity.CrossRepo.WideNativePortTile

/-! A warm terminal from an adjacent carrier reads its
retained lead, the typed prefix tape, and just the first
root of the active body. The active word itself is not
part of the recalled carrier. -/
namespace LogicUnity.CrossRepo.WideNativePortTailSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeArchiveWord WideNativeThirdPort
open LogicUnity.CrossRepo.WideNativeCarrierTransfer (frame preRows)
open LogicUnity.CrossRepo.WideNativeCompanionSource (rootRow)
open LogicUnity.CrossRepo.WideNativeThirdTransfer (cut front)
open LogicUnity.CrossRepo.WideNativeMovedEcho (cut_shape)
open LogicUnity.CrossRepo.WideNativePortRecallNames (band_names)
open LogicUnity.CrossRepo.WideNativePortWarmLanding (Landing)
open LogicUnity.CrossRepo.WideCompletionWord WideWarmExit
open LogicUnity.CrossRepo.WideArchive (Slice)

def withWord {n : ℕ} (C : Carrier n) (z : List ℕ) : Carrier n := { C with word := z }

def source {n : ℕ} (C : Carrier n) (z : List ℕ) : Slice :=
  ⟨C.port,(withWord C z).band++[rootRow C.u C.v (frame C z).owner]⟩

theorem source_stop {n : ℕ} (C : Carrier n) (z : List ℕ) :
    (source C z).stop=(frame C z).owner+1 := by
  simp [source,Slice.stop,Carrier.band_length,withWord,frame]
  omega

theorem first_kept {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) :
    (preRows C z++[rootRow C.u C.v (frame C z).owner])<+:cut (frame C z) n := by
  let F := frame C z
  have eq : mapRow (at3 F.u F.v F.w F.owner) (nodeRow 0 3)=rootRow C.u C.v F.owner := by
    change mapRow (at3 C.u C.v C.port F.owner) (nodeRow 0 3)=_
    simp [mapRow,at3,nodeRow,rootRow,adj]
  let rest := (nodeRow 0 4::(repeatWord n++[nodeRow 4 (5+3*n)])).map
    (mapRow (at3 F.u F.v F.w F.owner))
  refine ⟨rest,?_⟩
  change (F.older++[rootRow C.u C.v F.owner])++rest=F.older++front F n
  unfold front
  simp only [List.cons_append,List.map_cons,eq,List.append_assoc,List.nil_append,rest]

theorem source_present {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ} (W : Landing C z)
    (adj : C.port=C.v+1) {Q : Pat} (keep : W.chart.older<+:Q) :
    (source C z).Present Q := by
  let F := frame C z
  let n := 2*r+1
  have cutPre : cut F n<+:WideNativeMovedRun.preRows F n := by
    unfold WideNativeMovedRun.preRows
    rw [cut_shape F (show 0<n by dsimp [n]; omega)]
    exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)
  have p : (preRows C z++[rootRow C.u C.v F.owner])<+:Q :=
    (first_kept C adj z).trans (cutPre.trans (W.native_in.trans ((List.prefix_append ..).trans keep)))
  obtain ⟨D,e⟩ := p
  refine ⟨C.before,D,C.addr,?_⟩
  rw [←e]
  simp [source,Carrier.band,preRows,withWord,F,List.append_assoc]

theorem source_names {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) :
    ∀ r∈(source C z).rows,∀ x∈r.1,x≤(frame C z).owner+1 ∧
      (x<C.u ∨ x=C.u ∨ x=C.v ∨ C.v+1≤x) := by
  intro row hr x hx
  have uv := C.u_v
  have vw := C.v_port
  have wa := (frame C z).wa
  change C.port<(frame C z).owner at wa
  simp only [source,List.mem_append,List.mem_singleton] at hr
  rcases hr with band|rfl
  · have b := band_names (withWord C z) row band x hx
    have e := (withWord C z).band_bound row band x hx
    rw [Carrier.band_length] at e
    change x≤C.port+(1+span n z) at e
    change x<C.u ∨ x=C.u ∨ C.v≤x at b
    change x≤(C.port+1+span n z)+1 ∧ _
    omega
  · simp [rootRow] at hx
    omega

end LogicUnity.CrossRepo.WideNativePortTailSource

#print axioms LogicUnity.CrossRepo.WideNativePortTailSource.source_present
