import LogicUnity.CrossRepo.RawRankFan

/-! Exact rank transport may include an atom fan: one raw
path gives reachability, while all choices preserve the
same rank. This is stronger than a lower-bound path and
does not confuse a rank-constant limit with an M move. -/
namespace LogicUnity.CrossRepo.RawExactRoute

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawRankFan RawLiteralReach RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideNormalizationTrace

structure Exact (P Q : Pat) : Prop where
  reached : Reaches P Q
  rank : ∀ {α : Ordinal.{0}},HasRankRaw P α↔HasRankRaw Q α

theorem Exact.trans {P Q R : Pat} (F : Exact P Q) (G : Exact Q R) : Exact P R :=
  ⟨F.reached.trans G.reached,F.rank.trans G.rank⟩

theorem of_replay {P Q : Pat} {n : ℕ} (h : Replay n P Q) : Exact P Q :=
  ⟨replay_reaches h,h.rank_iff⟩

def exactFan {P Q : Pat} (F : Exact P Q) : Fan P where
  I := PUnit
  code := fun _=>Q
  reached := fun _=>F.reached
  numeric := by
    intro α
    rw [F.rank]
    have eq : (⨆ _ : PUnit,value Q)=value Q :=
      le_antisymm (Ordinal.iSup_le fun _=>le_rfl) (Ordinal.le_iSup _ PUnit.unit)
    rw [eq]
    exact ⟨fun h=>⟨fun _=>⟨α,h⟩,(value_eq h).symm⟩,
      fun ⟨all,e⟩=>e.symm ▸ value_rank (all PUnit.unit)⟩

end LogicUnity.CrossRepo.RawExactRoute
