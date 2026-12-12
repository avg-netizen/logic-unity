import LogicUnity.CrossRepo.WideFrozenFan
import LogicUnity.CrossRepo.RawExactRoute

/-! If the saved band holds one warm word, each recall
reactivates a zero-word tile. All its atom openings
have the same result. The whole sequence is thus one
rank-constant continuation, not a family of distinct
rank obligations. -/
namespace LogicUnity.CrossRepo.WideSingleFrozen

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideHeaderTileView
open LogicUnity.CrossRepo.WideHeaderRoom WideHeaderDryRead WideHeaderTileEntry
open LogicUnity.CrossRepo.WideFrozenBareResume WideFrozenFan WideHeaderRawPrimitive
open LogicUnity.CrossRepo.WideNormalizationTrace RawExactRoute

structure UniqueCall {k : ℕ} {T : Tile k} (B : HeaderBase T) (P : Pat) where
  exit : Pat
  exact : Exact P exit
  shell : Shell B exit

theorem atom_exact {k : ℕ} (T : Tile k) : Exact (T.pattern 0) T.stamp.atomPrefix :=
  ⟨tile_zero_reaches T,T.zero_rank⟩

theorem unique_frozen (t : ℕ) : ∀ {r : ℕ} (T : Tile (2*r)) (B : HeaderBase T),
    Stable B.beforeCompanion→Nonempty (UniqueCall B (T.frozen 1 t)) := by
  induction t with
  | zero =>
    intro r T B stable
    have go : Replay 0 (T.frozen 1 0) T.stamp.atomPrefix := by
      simpa only [Tile.frozen,Layout.blocks,List.append_nil] using Replay.done T.stamp.atomPrefix
    obtain ⟨Z⟩ := Callback.shell (B:=B) (w:=0) PUnit.unit stable
    exact ⟨⟨_,of_replay go,Z⟩⟩
  | succ t ih =>
    intro r T B stable
    obtain ⟨R⟩ := resume T 0 t
    let B' := returnedBaseOfRecall R
    let J : Callback B' 0 := PUnit.unit
    have peel := atom_exact (returned (T.atCopy 1 t) R.prefixRows R.a R.c R.stable R.addr R.order R.keep R.above)
    change Exact _ J.code at peel
    obtain ⟨W⟩ := recall_call B R J
    let U := reheadIn B W.room
    let base := reheadIn_base B W.room
    obtain ⟨N⟩ := ih U base W.room.stable
    have retain : B.beforeCompanion<+:W.room.prefixRows := by
      have p : B.beforeCompanion<+:T.chart.older := by
        rw [T.stamp.shape,B.shape]
        exact (List.prefix_append ..).trans (List.prefix_append ..)
      exact p.trans W.room.keep
    have all := ((of_replay R.replay).trans peel).trans ((of_replay W.route).trans N.exact)
    exact ⟨⟨_,all,liftShell N.shell retain⟩⟩

end LogicUnity.CrossRepo.WideSingleFrozen

#print axioms LogicUnity.CrossRepo.WideSingleFrozen.unique_frozen
