import LogicUnity.CrossRepo.WideStemForestEmit
import LogicUnity.CrossRepo.WideHeadTailNames

namespace LogicUnity.CrossRepo.WideStemForest

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideOuterHeadTail

theorem leads_named (H : Head) {a c j : ℕ} (aa : H.a≤a) (ac : a≤c) (cj : c≤j) (k : ℕ) :
    H.names (leads H a c j k) := by
  induction k with
  | zero => intro r h; simp [leads] at h
  | succ k ih =>
    intro r hr x hx
    rw [leads] at hr
    rcases List.mem_append.mp hr with old|new
    · exact ih r old x hx
    · obtain rfl := List.mem_singleton.mp new
      exact H.lead_named aa ac (by omega) x hx

theorem emit_named (H : Head) {a j : ℕ} (aa : H.a≤a) (aj : a≤j) (W : Wood) :
    H.names (emit H a j W) := by
  induction W generalizing a j with
  | nil => intro r h; simp [emit] at h
  | snoc L k K ihL ihK =>
    intro r hr x hx
    simp only [emit,List.mem_append,List.mem_singleton] at hr
    rcases hr with ((old|rfl)|stem)|inside
    · exact ihL aa aj r old x hx
    · exact H.first_named aa (by omega) x hx
    · exact leads_named H (a:=a) (c:=j+L.rows) (j:=j+L.rows+1)
        aa (by omega) (by omega) k r stem x hx
    · exact ihK (by omega : H.a≤j+L.rows) (by omega : j+L.rows≤j+L.rows+1+k) r inside x hx

end LogicUnity.CrossRepo.WideStemForest
