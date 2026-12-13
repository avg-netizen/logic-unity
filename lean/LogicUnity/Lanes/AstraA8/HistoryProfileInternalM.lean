import LogicUnity.Lanes.AstraA8.HistoryProfileArchiveFinish

/-! A genuinely moving high-head call internal to an aligned suffix
transports its literal M child, including completion. The predecessor
archive itself is preserved, allowing another internal test. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {H K B : Pat} {L : ℕ→Prop} {f : ℕ→ℕ} {r : R}

theorem archived_internal_M (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B++[r])) (w : Valid (K++B.map (mapRow f)++[mapRow f r]))
    (left : Stable H) (right : Stable K) (on : OnRows L (B++[r]))
    (hi : 3≤hd r) (inner : H.length<cutLo r)
    (fit : Fits (mapRow f r) (spanRows (K++B.map (mapRow f)) (mapRow f r))) :
    ∃ D, M (H++B++[r])=some (H++D) ∧
      M (K++B.map (mapRow f)++[mapRow f r])=some (K++D.map (mapRow f)) ∧
      ArchiveMap (H++D) (K++D.map (mapRow f)) f L ∧ OnRows L D := by
  obtain ⟨native,align⟩ := F.mirror v on inner fit
  have row := rowAt_last v
  have high : 3≤hd (mapRow f r) := by
    rw [F.head]
    exact F.big (on _ (by simp) _ (head_mem row)) hi
  let V := B++(spanRows (H++B) r).map (mapRow (act r))
  have cp : copied (H++B++[r])=some (H++V) := by
    rw [copied_of_fits v hi native,List.append_assoc]
  have cq : copied (K++B.map (mapRow f)++[mapRow f r])=some (K++V.map (mapRow f)) := by
    unfold V
    rw [copied_of_fits w high fit,align,List.append_assoc,List.map_append]
  have sup : OnRows L V := by
    intro t mt x mx
    rcases List.mem_append.mp mt with m|m
    · exact on _ (List.mem_append_left _ m) _ mx
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    by_cases lo : act r y≤H.length
    · have eq := (external row inner (native.dom _ mu _ my) lo).1
      have mb : u∈B := by
        unfold spanRows at mu
        rw [List.drop_append,List.drop_of_length_le (by omega),List.nil_append] at mu
        exact List.mem_of_mem_drop (List.mem_of_mem_take mu)
      exact eq.symm ▸ on _ (List.mem_append_left _ mb) _ my
    exact F.high _ (by omega)
  obtain ⟨eq,arc,body⟩ := archive_completed_append old F (copied_valid v cp) (copied_valid w cq)
    left right sup
  let D := (finish (H++V)).drop H.length
  have nat : finish (H++V)=H++D := by
    unfold D
    rw [finish_block (copied_valid v cp) left,List.drop_left]
  have pa := (finish_copy v cp).1
  have pb := (finish_copy w cq).1
  rw [eq] at pb arc
  rw [nat] at pa
  rw [nat,List.drop_left] at arc
  exact ⟨D,pa,pb,arc,body⟩

#print axioms archived_internal_M
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
