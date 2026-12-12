import LogicUnity.CrossRepo.WideCallbackFrontier
import LogicUnity.CrossRepo.WideFrozenFan

/-! Both kinds of warm reentry eliminate the ENTIRE
frozen copy count, not merely the first recall. The seed
criterion now goes back to the original older companions,
or to a real missing-name deletion. -/
namespace LogicUnity.CrossRepo.WideOriginalCompanionFrontier

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideBareWarmTile WideHeaderTileView WideHeaderRoom WideHeaderTileEntry
open LogicUnity.CrossRepo.WideLateTileReturn WideLateProducerRoom WideProducerStage
open LogicUnity.CrossRepo.WideHeaderDryRead WideFrozenFan
open LogicUnity.CrossRepo.WideActualLateReentry WideActualReentryFrontier
open LogicUnity.CrossRepo.WideWarmSourceSup WideEarlyBareRead
open LogicUnity.CrossRepo.WideCallbackFrontier (bareFan)
open LogicUnity.CrossRepo.WideCompletionWord (seed)
open LogicUnity.CrossRepo.RawRankFan RawMacroLeaves RawNumericLeaves RawLiteralReach

theorem all_tile_callbacks {r : ℕ} (G : Stage r) (R : ProducerRoom G.tile) (w : ℕ) :
    Nonempty (CallerFan G.base ((returnedTile R.room).pattern w)) := by
  let F := tileFan (returnedBase R.room) w
  have one (J : F.I) : Nonempty (CallerFan G.base (F.code J)) := by
    obtain ⟨W⟩ := dry_callback_reopens G R J
    let U := reheadIn G.base W.room
    let B := reheadIn_base G.base W.room
    let F' := frozenFan U B G.q G.t W.room.stable
    have retain : G.base.beforeCompanion<+:W.room.prefixRows := by
      have p : G.base.beforeCompanion<+:G.original.chart.older := by
        rw [G.original.stamp.shape,G.base.shape]
        exact (List.prefix_append ..).trans (List.prefix_append ..)
      exact p.trans W.room.keep
    have lift : CallerFan G.base (U.frozen G.q G.t) :=
      ⟨F'.fan,fun i=>by obtain ⟨S⟩ := F'.calls i; exact ⟨liftShell S retain⟩⟩
    exact ⟨lift.prepend W.run⟩
  let S := fun J : F.I=>Classical.choice (one J)
  exact ⟨⟨F.join (fun J=>(S J).fan),fun i=>(S i.1).calls i.2⟩⟩

theorem zero_leaf_calls (L : WarmBareLeaf) (z : L.r=0) :
    ∃ F : FrozenRead L.code,Nonempty (CallerFan F.base L.code) := by
  obtain ⟨F⟩ := WideWarmReentryFrontier.zero_reader L z
  let U := reheadIn F.base F.room
  let B := reheadIn_base F.base F.room
  let W := frozenFan (r:=0) U B F.q F.t F.room.stable
  have keep : F.base.beforeCompanion<+:F.room.prefixRows := by
    have p : F.base.beforeCompanion<+:F.tile.chart.older := by
      rw [F.tile.stamp.shape,F.base.shape]
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    exact p.trans F.room.keep
  have g : CallerFan F.base (U.frozen F.q F.t) :=
    ⟨W.fan,fun i=>by obtain ⟨S⟩ := W.calls i; exact ⟨liftShell S keep⟩⟩
  exact ⟨F,⟨g.prepend F.replay⟩⟩

theorem reduce_leaf (L : WarmBareLeaf) : Nonempty (Fan L.code) := by
  by_cases z : L.r=0
  · obtain ⟨_,⟨F⟩⟩ := zero_leaf_calls L z
    exact ⟨F.fan⟩
  · obtain ⟨_,e⟩ := actual_positive_exit L z
    cases e with
    | deleted T A a c n run => exact ⟨single run⟩
    | returned G _ R w n run =>
      obtain ⟨F⟩ := all_tile_callbacks G R w
      exact ⟨(F.prepend run).fan⟩

noncomputable def companionFan : Fan seed :=
  bareFan.join (fun L=>Classical.choice (reduce_leaf L))

theorem seed_rank_iff_original_companions {α : Ordinal.{0}} :
    HasRankRaw seed α ↔ (∀ i : companionFan.I,Ranked (companionFan.code i)) ∧
      α=⨆ i : companionFan.I,value (companionFan.code i) :=
  companionFan.numeric

end LogicUnity.CrossRepo.WideOriginalCompanionFrontier

#print axioms LogicUnity.CrossRepo.WideOriginalCompanionFrontier.seed_rank_iff_original_companions
