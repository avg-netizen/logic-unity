import LogicUnity.CrossRepo.WideOriginalCompanionFrontier
import LogicUnity.CrossRepo.WideCallerBookFan

/-! The saved producer retains its actual older ticket book.
Both early and late rereads run that entire book before
handing the final, precisely tagged caller back to the
native rank problem. -/
namespace LogicUnity.CrossRepo.WideActualHeaderRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmTile WideHeaderTileView WideHeaderRoom
open LogicUnity.CrossRepo.WideHeaderTicket WideHeaderDryRead WideFrozenFan WideCallerBookFan
open LogicUnity.CrossRepo.WideHeaderTileEntry WideLateProducerRoom WideLateTileReturn WideProducerStage
open LogicUnity.CrossRepo.WideWarmSourceSup WideEarlyBodyOrigin WideWarmSweepSource WideEarlyBareRead
open LogicUnity.CrossRepo.WideOuterHeadBody WideActualLateReentry
open LogicUnity.CrossRepo.WideNormalizationTrace RawRankFan RawLiteralReach RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideCallbackFrontier (bareFan)
open LogicUnity.CrossRepo.WideCompletionWord (seed)

theorem roots_from_frozen {r n : ℕ} {P : Pat} (G : Stage r) (proof : Provenance G.base)
    (F : Room G.original) (run : Replay n P ((reheadIn G.base F).frozen G.q G.t)) :
    Nonempty (RootFan r proof.tag P F.prefixRows) := by
  let U := reheadIn G.base F
  let B := reheadIn_base G.base F
  let W := frozenFan U B G.q G.t F.stable
  have one (i : W.fan.I) : Nonempty (RootFan r proof.tag (W.fan.code i) F.prefixRows) := by
    obtain ⟨S⟩ := W.calls i
    have retained : F.prefixRows<+:S.before := S.keep
    let C : CallFrame proof.book (W.fan.code i) :=
      CallFrame.ofShell (B:=B) (D:=proof.book) S (proof.book.extend proof.kept (F.keep.trans retained))
    let Z := bookFan C
    exact ⟨⟨Z.fan,fun j=>by
      obtain ⟨K,keep⟩ := Z.calls j
      exact ⟨K,retained.trans keep⟩⟩⟩
  let Q := fun i : W.fan.I=>Classical.choice (one i)
  let inner := W.fan.join (fun i=>(Q i).fan)
  exact ⟨⟨(single run).join (fun _=>inner),fun j=>(Q j.2.1).calls j.2.2⟩⟩

theorem roots_from_return {r : ℕ} (G : Stage r) (proof : Provenance G.base)
    (R : ProducerRoom G.tile) (w : ℕ) :
    Nonempty (RootFan r proof.tag ((returnedTile R.room).pattern w) R.room.before) := by
  let F := tileFan (returnedBase R.room) w
  have one (J : F.I) : Nonempty (RootFan r proof.tag (F.code J) R.room.before) := by
    obtain ⟨W,retained⟩ := dry_callback_reopens_keeps G R J
    obtain ⟨Z⟩ := roots_from_frozen G proof W.room W.run
    exact ⟨⟨Z.fan,fun i=>by
      obtain ⟨S,keep⟩ := Z.calls i
      exact ⟨S,retained.trans keep⟩⟩⟩
  let P := fun J : F.I=>Classical.choice (one J)
  exact ⟨⟨F.join (fun J=>(P J).fan),fun i=>(P i.1).calls i.2⟩⟩

theorem early_stage_root {h d : ℕ} {B D : Body h d} (G : Stage 0) (proof : Provenance G.base)
    (n : ℕ) (source : SiteBody B.prefix B.H.a 0 (G.tile.chart.copy n).site) (read : B.reads D) :
    ∃ pre,Nonempty (RootFan 0 proof.tag D.prefix pre) := by
  let C := G.tile.chart.copy n
  have old : G.tile.chart.older<+:C.older := List.prefix_append ..
  obtain ⟨cut,a⟩ := source.zero rfl
  obtain ⟨R,run⟩ := copied_early_reader_exact G.base C G.q G.t G.u_eq G.v_eq G.parent_eq
    (G.older.trans old) (G.frozen_in.trans old) cut a read
  exact ⟨R.prefixRows,roots_from_frozen G proof R run⟩

theorem early_root_of_source {h d : ℕ} {B D : Body h d} (source : TileOrigin 0 B.prefix B.H.a)
    (read : B.reads D) : ∃ tag pre,Nonempty (RootFan 0 tag D.prefix pre) := by
  cases source with
  | initial T B n h =>
    obtain ⟨pre,R⟩ := early_stage_root (.initial T B) (Provenance.initial B) n h read
    exact ⟨_,pre,R⟩
  | archived T B proof q t n h =>
    obtain ⟨pre,R⟩ := early_stage_root (.archive T B q t) proof n h read
    exact ⟨_,pre,R⟩

theorem zero_root_of_source {r h d : ℕ} {B D : Body h d} (source : TileOrigin r B.prefix B.H.a)
    (zero : r=0) (read : B.reads D) : ∃ tag pre,Nonempty (RootFan 0 tag D.prefix pre) := by
  subst r
  exact early_root_of_source source read

inductive RootEndpoint (P : Pat) : Prop
  | tagged {r : ℕ} (tag : Tag) : CallFrame (Book.root : Book r tag tag) P→RootEndpoint P
  | deleted {k : ℕ} (T : WideWarmRun.HeadSite k) (A : Pat) (a c : ℕ) :
    P=A++WideWarmRibbon.evens [T.u,T.v,T.v+1] (WideWarmSweep.bottomSpine T false) a c→RootEndpoint P

structure TerminalFan (P : Pat) where
  fan : Fan P
  terminal : ∀ i,RootEndpoint (fan.code i)

theorem original_root_leaf (L : WarmBareLeaf) : Nonempty (TerminalFan L.code) := by
  by_cases zero : L.r=0
  · have trace := L.source.tile
    rw [←L.prefix_eq,←L.owner_eq] at trace
    obtain ⟨tag,_,⟨F⟩⟩ := zero_root_of_source trace zero L.copy
    exact ⟨⟨F.fan,fun i=>by obtain ⟨S,_⟩ := F.calls i; exact .tagged tag S⟩⟩
  · obtain ⟨_,E⟩ := actual_positive_exit L zero
    cases E with
    | deleted T A a c n run => exact ⟨⟨single run,fun _=>.deleted T A a c rfl⟩⟩
    | returned G history R w n run =>
      obtain ⟨F⟩ := roots_from_return G history R w
      exact ⟨⟨(single run).join (fun _=>F.fan),fun i=>by
        obtain ⟨S,_⟩ := F.calls i.2
        exact .tagged history.tag S⟩⟩

noncomputable def leafRootFan (L : WarmBareLeaf) : TerminalFan L.code := Classical.choice (original_root_leaf L)

noncomputable def seedRootFan : TerminalFan seed :=
  ⟨bareFan.join (fun L=>(leafRootFan L).fan),fun i=>(leafRootFan i.1).terminal i.2⟩

theorem seed_rank_iff_tagged_roots {α : Ordinal.{0}} :
    HasRankRaw seed α ↔
      (∀ i : seedRootFan.fan.I,Ranked (seedRootFan.fan.code i)) ∧ α=⨆ i : seedRootFan.fan.I,value (seedRootFan.fan.code i) :=
  seedRootFan.fan.numeric

end LogicUnity.CrossRepo.WideActualHeaderRoot

#print axioms LogicUnity.CrossRepo.WideActualHeaderRoot.seed_rank_iff_tagged_roots
