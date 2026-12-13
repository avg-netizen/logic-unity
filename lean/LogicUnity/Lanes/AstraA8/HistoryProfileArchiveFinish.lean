import LogicUnity.Lanes.AstraA8.HistoryProfileArchive

/-! A profile certificate at each upper gap root suffices for the
entire completion sweep. This covers routes that really enter the
older context, not just internal completion. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {H K B : Pat} {L : ℕ→Prop} {f : ℕ→ℕ}

theorem finish_of_profiles (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (left : Stable H) (right : Stable K) (on : OnRows L B)
    (profiles : ∀ r∈B, suitable r.1=true →
      (∀ x∈Profile (H++B) (gapHi r), L x) ∧
      Profile (K++B.map (mapRow f)) (f (gapHi r))=(Profile (H++B) (gapHi r)).map f) :
    finish (K++B.map (mapRow f))=K++((finish (H++B)).drop H.length).map (mapRow f) := by
  let g := clip L (H.length+1) f
  have mapEq : B.map (mapRow g)=B.map (mapRow f) := clip_map on
  have cg := Ren.clip F
  have shape := clip_placement F
  have endEq : g (H.length+1)=K.length+1 := by
    rw [show g=clip L (H.length+1) f by rfl,cg.shift _ (by omega)]
    have := F.le
    omega
  have supported (r : R) (m : r∈B) (suit : suitable r.1=true) :
      L (gapLo r) ∧ L (gapHi r) ∧ gapLo r<gapHi r ∧ gapHi r≤(H++B).length := by
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem (List.mem_append_right H m)
    have row := v.rows j hj
    rw [e] at row
    have b := gap_bounds row suit
    have length := suitable_size row suit
    refine ⟨?_,?_,b.1,by omega⟩
    · unfold gapLo
      rw [List.getD_eq_getElem _ _ (by omega : r.2-1<r.1.length)]
      exact on _ m _ (List.getElem_mem _)
    unfold gapHi
    rw [List.getD_eq_getElem _ _ (by omega : r.2<r.1.length)]
    exact on _ m _ (List.getElem_mem _)
  have validG : Valid (K++B.map (mapRow g)) := by rwa [mapEq]
  have routes : Routes (H++B) (K++B.map (mapRow g)) g B := by
    intro r m suit
    obtain ⟨lo,hi,_,_⟩ := supported r m suit
    obtain ⟨haveAll,e⟩ := profiles r m suit
    apply route_of_profile_agreement cg v validG (List.mem_append_right _ m)
      (List.mem_append_right _ (List.mem_map_of_mem m)) suit lo haveAll
    rw [mapEq,clip_eq hi,e]
    exact List.map_congr_left (fun x mx=>(clip_eq (haveAll _ mx)).symm)
  have sweep := transport v validG left right shape endEq routes
  rw [mapEq] at sweep
  have allCong : OnRows L ((finish (H++B)).drop H.length) := by
    rw [finish_block v left,List.drop_left]
    apply sweep_support on (by simp only [OnRows,List.not_mem_nil];intros;contradiction)
    · intro r m suit x mx
      obtain ⟨_,_,order,bound⟩ := supported r m suit
      have has := (profiles _ m suit).1
      have inPath : x∈inserted (H++B) (gapLo r) (gapHi r) := List.mem_reverse.mp mx
      rw [insertion_profile v order bound] at inPath
      exact has _ ((List.takeWhile_sublist _).subset inPath)
    exact fun x hx=>F.high _ (by omega)
  rwa [show g=clip L (H.length+1) f by rfl, clip_map allCong] at sweep

/-- The same theorem with edge certificates instead of whole-history
equality. ArchiveMap provides only predecessor data on the marked set. -/
theorem finish_of_archive (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (left : Stable H) (right : Stable K) (on : OnRows L B)
    (archive : ArchiveMap (H++B) (K++B.map (mapRow f)) f L) :
    finish (K++B.map (mapRow f))=K++((finish (H++B)).drop H.length).map (mapRow f) := by
  apply finish_of_profiles F v w left right on
  intro r m s
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem (List.mem_append_right H m)
  have row := v.rows j hj
  rw [e] at row
  have b := gap_bounds row s
  have shape := suitable_size row s
  have rooted : L (gapHi r) := by
    unfold gapHi
    rw [List.getD_eq_getElem _ _ (by omega : r.2<r.1.length)]
    exact on _ m _ (List.getElem_mem _)
  have inP : gapHi r≤(H++B).length := by omega
  exact ⟨archive.support v rooted inP,archive.profile v rooted inP⟩

theorem finish_complete {C : Pat} (v : Valid C) : Valid (finish C) ∧ Stable (finish C) := by
  have e := schedule_eq v le_rfl ([] : Pat)
  rw [List.take_length,List.append_nil] at e
  have valid : Valid (finish C) := by
    unfold finish
    rw [←e]
    apply complete_list (Q:=C) v
    · apply List.Pairwise.sublist (List.filter_sublist ..)
      exact List.pairwise_lt_range.reverse
    intro k hk
    have m := List.mem_filter.mp hk
    have h := List.mem_range.mp (List.mem_reverse.mp m.1)
    exact ⟨h,h,rfl,by simpa only [List.getD_eq_getElem _ _ h] using m.2⟩
  refine ⟨valid,RawStableSweep.to_stable valid ?_⟩
  unfold finish
  rw [←e]
  exact RawStableSweep.sweep_ready C C.length v le_rfl rfl (fun j ge lt=>(Nat.not_lt_of_ge ge lt).elim)

/-- Archives of old predecessor edges suffice for arbitrary-width
completion transport, and the completed writes carry the same archive
condition forward. -/
theorem archive_completed_append (old : ArchiveMap H K f L)
    (F : Ren H.length K.length L f) (v : Valid (H++B))
    (w : Valid (K++B.map (mapRow f))) (left : Stable H) (right : Stable K) (on : OnRows L B) :
    finish (K++B.map (mapRow f))=K++((finish (H++B)).drop H.length).map (mapRow f) ∧
      ArchiveMap (finish (H++B)) (finish (K++B.map (mapRow f))) f L ∧
      OnRows L ((finish (H++B)).drop H.length) := by
  have a := old.append F v on
  have e := finish_of_archive F v w left right on a
  let D := (finish (H++B)).drop H.length
  have eq : H++D=finish (H++B) := by
    unfold D
    rw [finish_block v left,List.drop_left]
  have s : OnRows L D := by
    unfold D
    rw [finish_block v left,List.drop_left]
    apply sweep_support on (by simp only [OnRows,List.not_mem_nil];intros;contradiction)
    · intro r mr suit x mx
      obtain ⟨j,hj,er⟩ := List.getElem_of_mem (List.mem_append_right H mr)
      have row := v.rows j hj
      rw [er] at row
      have b := gap_bounds row suit
      have sz := suitable_size row suit
      have bound : gapHi r≤(H++B).length := by omega
      have rooted : L (gapHi r) := by
        unfold gapHi
        rw [List.getD_eq_getElem _ _ (by omega : r.2<r.1.length)]
        exact on _ mr _ (List.getElem_mem _)
      have covered := a.support v rooted bound
      have mi : x∈inserted (H++B) (gapLo r) (gapHi r) := List.mem_reverse.mp mx
      rw [insertion_profile v b.1 bound] at mi
      exact covered _ ((List.takeWhile_sublist _).subset mi)
    exact fun x hx=>F.high _ (by omega)
  have vc : Valid (H++D) := by
    rw [eq]
    -- Completing an ordinary copy is not required for validity of
    -- this sweep; the existing stable sweep preserves validity.
    exact (finish_complete v).1
  refine ⟨e,?_,s⟩
  rw [e,←eq,List.drop_left]
  exact old.append F vc s

#print axioms finish_of_profiles
#print axioms finish_of_archive
#print axioms finish_complete
#print axioms archive_completed_append
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
