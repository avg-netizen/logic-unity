import LogicUnity.Lanes.AstraA8.HistoryProfileArchiveFinish

/-! It is the demanded completion routes, not the unqueried parts
of a predecessor archive, that have to agree at a return. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {H K B : Pat} {L : ℕ→Prop} {f : ℕ→ℕ}

/-- The exact route lists that the suffix will request, on both
ordinary copies, without assumptions on unqueried old slots. -/
def DemandedRoutes (H K : Pat) (L : ℕ→Prop) (f : ℕ→ℕ) (B : Pat) : Prop :=
  ∀ r∈B, suitable r.1=true →
    (∀ x∈names (H++B) r,L x) ∧
    names (K++B.map (mapRow f)) (mapRow f r)=(names (H++B) r).map f

/-- Transport the previously paid sweep in front of a
new tail whose names are already supported. The tail can be
a strict fragment of the next completion packet. -/
theorem map_demanded_sweep_tail {D : Pat} (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (on : OnRows L B) (demand : DemandedRoutes H K L f B) (tail : OnRows L D) :
    (sweep (H++B) (H.length+1) B D).map (mapRow f)=
      sweep (K++B.map (mapRow f)) (K.length+1) (B.map (mapRow f)) (D.map (mapRow f)) ∧
    OnRows L (sweep (H++B) (H.length+1) B D) := by
  let g := clip L (H.length+1) f
  have same : B.map (mapRow g)=B.map (mapRow f) := clip_map on
  have validG : Valid (K++B.map (mapRow g)) := same.symm ▸ w
  have routes : Routes (H++B) (K++B.map (mapRow g)) g B := by
    intro r mr awake
    have rmap : mapRow g r=mapRow f r := by
      unfold mapRow
      rw [List.map_congr_left (fun x m=>clip_eq (on r mr x m))]
    have part : mapRow g r∈K++B.map (mapRow g) :=
      List.mem_append_right _ (List.mem_map_of_mem mr)
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem part
    have row := validG.rows i hi
    rw [e] at row
    have live : suitable (mapRow g r).1=true := by simpa only [mapRow,suitable,List.length_map] using awake
    have bounds := gap_bounds row live
    apply (names_iff validG bounds.1 (by omega)).mp
    rw [same,rmap,(demand r mr awake).2]
    exact List.map_congr_left (fun x m=>(clip_eq ((demand r mr awake).1 x m)).symm)
  have fg := clip_placement F
  have a : g (H.length+1)=K.length+1 := by
    change clip L (H.length+1) f (H.length+1)=K.length+1
    rw [(Ren.clip F).shift _ (by omega)]
    have := F.le
    omega
  have marked : OnRows L (sweep (H++B) (H.length+1) B D) := by
    exact sweep_support on tail (fun r m h=>(demand r m h).1)
      (fun x hx=>F.high _ (by omega))
  have scan := map_sweep (D:=D) validG (List.subset_append_right ..) fg routes
  rw [a,same,show g=clip L (H.length+1) f from rfl,clip_map marked,clip_map tail] at scan
  exact ⟨scan,marked⟩

theorem finish_of_demanded_routes (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (left : Stable H) (right : Stable K)
    (on : OnRows L B) (demand : DemandedRoutes H K L f B) :
    finish (K++B.map (mapRow f))=K++((finish (H++B)).drop H.length).map (mapRow f) ∧
    OnRows L ((finish (H++B)).drop H.length) := by
  obtain ⟨scan,onOut⟩ := map_demanded_sweep_tail (D:=[]) F v w on demand
    (by simp [OnRows])
  rw [List.map_nil] at scan
  rw [finish_block w right,finish_block v left,List.drop_left]
  exact ⟨congrArg (K++·) scan.symm,onOut⟩

theorem demanded_of_archive (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f))) (on : OnRows L B) :
    DemandedRoutes H K L f B := by
  intro r mr su
  have a := old.append F v on
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem (List.mem_append_right H mr)
  have row := v.rows j hj
  rw [e] at row
  have g := gap_bounds row su
  have size := suitable_size row su
  have high : L (gapHi r) := by
    unfold gapHi
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact on _ mr _ (List.getElem_mem _)
  have low : L (gapLo r) := by
    unfold gapLo
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact on _ mr _ (List.getElem_mem _)
  have hb : gapHi r≤(H++B).length := by omega
  have profile := a.profile v high hb
  have support := a.support v high hb
  have useRoutes := route_of_profile_agreement F v w (List.mem_append_right H mr)
    (List.mem_append_right K (List.mem_map_of_mem mr)) su low support profile
  obtain ⟨z,hz,ze⟩ := List.getElem_of_mem (List.mem_append_right K (List.mem_map_of_mem (f:=mapRow f) mr))
  have rZ := w.rows z hz
  rw [ze] at rZ
  have ss : suitable (mapRow f r).1=true := by simpa only [mapRow,suitable,List.length_map] using su
  have gZ := gap_bounds rZ ss
  refine ⟨?_,(names_iff w gZ.1 (by omega)).mpr useRoutes⟩
  intro x mx
  have member := List.mem_reverse.mp mx
  rw [insertion_profile v g.1 hb] at member
  exact support x ((List.takeWhile_sublist _).subset member)

/-- Exact route demands reduce to the first old segment. The parts
of the route within the paired appended suffix are automatic. -/
theorem demanded_routes_iff_seams (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f))) (on : OnRows L B) :
    DemandedRoutes H K L f B ↔ ∀ r∈B, suitable r.1=true →
      (∀ x∈names (H++B) r,L x) ∧
      SeamDemand (K++B.map (mapRow f)) H.length (gapLo r) f (gapHi r) (names (H++B) r).reverse := by
  unfold DemandedRoutes
  apply forall_congr' fun r=>forall_congr' fun m=>forall_congr' fun su=>and_congr_right' ?_
  obtain ⟨i,hi,atI⟩ := List.getElem_of_mem (List.mem_append_right H m)
  have row := v.rows i hi
  rw [atI] at row
  obtain ⟨j,hj,atJ⟩ := List.getElem_of_mem (List.mem_append_right K (List.mem_map_of_mem (f:=mapRow f) m))
  have tgt := w.rows j hj
  rw [atJ] at tgt
  have bs := gap_bounds row su
  have su' : suitable (mapRow f r).1=true := by simpa only [mapRow,suitable,List.length_map] using su
  have bt := gap_bounds tgt su'
  have sb := suitable_size row su
  have lower : L (gapLo r) := by
    unfold gapLo
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact on _ m _ (List.getElem_mem _)
  have native := (names_iff v bs.1 (by omega : gapHi r≤(H++B).length)).mp rfl
  have eqL : gapLo (mapRow f r)=f (gapLo r) := by simp only [gapLo,mapRow,F.get]
  have eqH : gapHi (mapRow f r)=f (gapHi r) := by simp only [gapHi,mapRow,F.get]
  rw [names_iff w bt.1 (by omega : gapHi (mapRow f r)≤(K++B.map (mapRow f)).length),
    eqL,eqH,←List.map_reverse]
  exact path_iff_seam F v on lower (by omega) native

#print axioms demanded_routes_iff_seams
#print axioms finish_of_demanded_routes
#print axioms demanded_of_archive
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
