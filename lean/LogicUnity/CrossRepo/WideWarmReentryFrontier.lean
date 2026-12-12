import LogicUnity.CrossRepo.WideEarlyBareRead
import LogicUnity.CrossRepo.WideWarmNormalFrontier

/-! The actual zero-word leaves have a further, exact
unpaid reduction. The new frontier does not ask for the
rank of a syntactically similar header: it is the exact
copied older companion, or its active recall. -/
namespace LogicUnity.CrossRepo.WideWarmReentryFrontier

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideWarmSourceSup WideWarmNormalFrontier WideEarlyBareRead
open LogicUnity.CrossRepo.WideHeaderRoom WideFrozenBareResume
open LogicUnity.CrossRepo.WideBareWarmTileReturn
open LogicUnity.CrossRepo.WideCompletionWord (seed)
open LogicUnity.CrossRepo.WideNormalizationTrace RawRankBound RawLiteralReach RawMacroLeaves RawNumericLeaves

theorem zero_reader (L : WarmBareLeaf) (zero : L.r=0) : Nonempty (FrozenRead L.code) := by
  have src := L.source.early zero
  rw [←L.prefix_eq,←L.owner_eq] at src
  exact early_reader src L.copy

inductive Frontier (L : WarmBareLeaf) : Pat→Prop
  | companion (zero : L.r=0) (F : FrozenRead L.code) :
      F.q=0 ∨ F.t=0→Frontier L (reheadIn F.base F.room).stamp.atomPrefix
  | resumed (zero : L.r=0) (F : FrozenRead L.code) {q t : ℕ}
      (R : Resumed (r:=0) (reheadIn F.base F.room) q t) (hq : F.q=q+1) (ht : F.t=t+1) :
      Frontier L ((returned ((reheadIn F.base F.room).atCopy (q+1) t)
        R.prefixRows R.a R.c R.stable R.addr R.order R.keep R.above).pattern q)
  | normal (pos : L.r≠0) : Frontier L (normalLeaf L)

theorem Frontier.replay {L : WarmBareLeaf} {Q : Pat} (S : Frontier L Q) : ∃ n,Replay n L.code Q := by
  cases S with
  | companion _ F z =>
    let U := reheadIn F.base F.room
    have r := F.replay
    change Replay 1 L.code (U.frozen F.q F.t) at r
    rcases z with h|h
    · rw [h] at r
      exact ⟨_,r.append (zero_frozen U F.t)⟩
    · rw [h] at r
      exact ⟨1,by simpa only [WideBareWarmTile.Tile.frozen,LogicUnity.Lanes.AstraA2.Layout.blocks,List.append_nil] using r⟩
  | @resumed _ F q t R hq ht =>
    have r := F.replay
    change Replay 1 L.code ((reheadIn F.base F.room).frozen F.q F.t) at r
    rw [hq,ht] at r
    exact ⟨_,r.append R.replay⟩
  | normal _ => exact normal_replay L

theorem frontier_exists (L : WarmBareLeaf) : ∃ Q,Frontier L Q := by
  by_cases z : L.r=0
  · obtain ⟨F⟩ := zero_reader L z
    cases hq : F.q with
    | zero => exact ⟨_,.companion z F (Or.inl hq)⟩
    | succ q =>
      cases ht : F.t with
      | zero => exact ⟨_,.companion z F (Or.inr ht)⟩
      | succ t =>
        obtain ⟨R⟩ := resume (r:=0) (reheadIn F.base F.room) q t
        exact ⟨_,.resumed z F R hq ht⟩
  · exact ⟨_,.normal z⟩

noncomputable def reentryLeaf (L : WarmBareLeaf) : Pat := Classical.choose (frontier_exists L)

theorem reentry_leaf (L : WarmBareLeaf) : Frontier L (reentryLeaf L) :=
  Classical.choose_spec (frontier_exists L)

theorem reentry_replay (L : WarmBareLeaf) : ∃ n,Replay n L.code (reentryLeaf L) :=
  (reentry_leaf L).replay

theorem Frontier.path_from_seed {L : WarmBareLeaf} {Q : Pat} (S : Frontier L Q) : Reaches seed Q := by
  obtain ⟨_,r⟩ := S.replay
  exact L.path_from_seed.trans (replay_reaches r)

theorem seed_rank_iff_reentry_sup {α : Ordinal.{0}} : HasRankRaw seed α ↔
    (∀ L : WarmBareLeaf,Ranked (reentryLeaf L)) ∧ α=⨆ L : WarmBareLeaf,value (reentryLeaf L) := by
  have same {β : Ordinal.{0}} (L : WarmBareLeaf) : HasRankRaw L.code β ↔ HasRankRaw (reentryLeaf L) β := by
    obtain ⟨_,run⟩ := reentry_replay L
    exact run.rank_iff
  have rank (L : WarmBareLeaf) : Ranked L.code ↔ Ranked (reentryLeaf L) :=
    ⟨fun ⟨_,h⟩=>⟨_,(same L).mp h⟩,fun ⟨_,h⟩=>⟨_,(same L).mpr h⟩⟩
  have values (h : ∀ L : WarmBareLeaf,Ranked L.code) :
      bareSup=⨆ L : WarmBareLeaf,value (reentryLeaf L) := by
    exact congrArg (fun f : WarmBareLeaf→Ordinal.{0}=>⨆ L,f L) (funext fun L=>
      (value_eq ((same L).mp (value_rank (h L)))).symm)
  rw [seed_rank_iff_warm_sup]
  exact ⟨fun ⟨h,e⟩=>⟨fun L=>(rank L).mp (h L),e.trans (values h)⟩,
    fun ⟨h,e⟩=>⟨fun L=>(rank L).mpr (h L),e.trans (values (fun L=>(rank L).mpr (h L))).symm⟩⟩

end LogicUnity.CrossRepo.WideWarmReentryFrontier

#print axioms LogicUnity.CrossRepo.WideWarmReentryFrontier.seed_rank_iff_reentry_sup
