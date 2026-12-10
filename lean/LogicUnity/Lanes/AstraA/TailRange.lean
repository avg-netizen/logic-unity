import LogicUnity.Lanes.AstraA.U5Range
import LogicUnity.Lanes.AstraA.Tail

namespace LogicUnity.Lanes.AstraA
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5

theorem tailTerm_upper (x : TailTerm) : x.value ≤ siblingOrdinal := by
  cases x with
  | core u _ => exact (u5_bound u).1.le
  | tail r i l k hr hi hl hk =>
    change tailValue r i l k ≤ _
    unfold tailValue
    rw [(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
      (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
      (isNormal_add_right (t5 r)).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    have bound := (u5_bound (atSite r i (repPending k n l))).1.le
    rwa [atSite_val, op_repPending] at bound

theorem tail_raw_range (α : O) : (∃ x : TailTerm, HasRankRaw x.rows α) ↔ α ≤ siblingOrdinal := by
  constructor
  · rintro ⟨x,hx⟩
    rw [(x.rank_iff α).1 hx]
    exact tailTerm_upper x
  · intro h
    rcases h.lt_or_eq with h | rfl
    · obtain ⟨x,ht,hr⟩ := (Range.u5_raw_range α).2 h
      exact ⟨.core x ht,hr⟩
    · exact ⟨.tail .nil .nil .nil .nil .nil .nil .nil .nil,raw_rank_sibling⟩

end LogicUnity.Lanes.AstraA

#print axioms LogicUnity.Lanes.AstraA.tail_raw_range
