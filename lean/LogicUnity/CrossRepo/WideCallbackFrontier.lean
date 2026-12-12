import LogicUnity.CrossRepo.WideActualReentryFrontier
import LogicUnity.CrossRepo.RawRankFan

/-! The positive reentered tile may itself make limit
choices. Flatten those choices into the seed frontier
only after their exact dry callbacks have returned to the
older frozen source. -/
namespace LogicUnity.CrossRepo.WideCallbackFrontier

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideWarmSourceSup WideActualReentryFrontier WideActualLateReentry
open LogicUnity.CrossRepo.WideProducerStage WideLateTileReturn WideLateProducerRoom
open LogicUnity.CrossRepo.WideHeaderTileEntry WideNormalizationTrace
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves RawLiteralReach
open LogicUnity.CrossRepo.WideCompletionWord (seed)
open LogicUnity.CrossRepo.RawRankFan

noncomputable def after_return {r : ℕ} (G : Stage r) (R : ProducerRoom G.tile) (w : ℕ) :
    Fan ((returnedTile R.room).pattern w) where
  I := Callback (returnedBase R.room) w
  code := callbackCode G R
  reached := by
    intro J
    obtain ⟨_,run⟩ := callback_replay G R J
    exact J.reached.trans (replay_reaches run)
  numeric := reentered_numeric G R w

theorem fiber_exists (L : WarmBareLeaf) : Nonempty (Fan L.code) := by
  obtain ⟨Q,E⟩ := exists_endpoint L
  cases E with
  | early _ E =>
    obtain ⟨_,run⟩ := E.replay
    exact ⟨single run⟩
  | late _ E =>
    cases E with
    | deleted T A a c n run => exact ⟨single run⟩
    | returned G _ R w n run => exact ⟨(single run).join (fun _=>after_return G R w)⟩

def bareFan : Fan seed where
  I := WarmBareLeaf
  code := WarmBareLeaf.code
  reached := WarmBareLeaf.path_from_seed
  numeric := seed_rank_iff_warm_sup

noncomputable def finalFan : Fan seed :=
  bareFan.join (fun L=>Classical.choice (fiber_exists L))

theorem seed_rank_iff_callback_frontier {α : Ordinal.{0}} :
    HasRankRaw seed α ↔ (∀ i : finalFan.I,Ranked (finalFan.code i)) ∧
      α=⨆ i : finalFan.I,value (finalFan.code i) :=
  finalFan.numeric

end LogicUnity.CrossRepo.WideCallbackFrontier

#print axioms LogicUnity.CrossRepo.WideCallbackFrontier.seed_rank_iff_callback_frontier
