import LogicUnity.CrossRepo.WideOriginalEmptyCarrierFrontier
import LogicUnity.CrossRepo.WideExhaustedRoomCall

/-! The terminal source witness is colder than a generic
archived tile. The last warm birth already consumed the
last live saved copy of a single-word ticket. Its older
book is dry. Consequently each actual bare leaf has a
single rank-constant route to a literal empty carrier. -/
namespace LogicUnity.CrossRepo.WideActualDryReturn

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideProducerStage WideHeaderRoom WideEarlyBareRead WideActualLateReentry
open LogicUnity.CrossRepo.WideEarlyBodyOrigin WideWarmSourceSup WideOuterHeadBody
open LogicUnity.CrossRepo.WideNativeRootSource WideBareWarmTile
open LogicUnity.CrossRepo.WideSingleFrozen WideHeaderTileEntry WideLateTileReturn WideLateProducerRoom
open LogicUnity.CrossRepo.WideOriginalEmptyCarrierFrontier WideExhaustedRoomCall
open LogicUnity.CrossRepo.WideHeaderTicket (Provenance Tag)
open LogicUnity.CrossRepo.RawExactRoute RawRankFan RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideNormalizationTrace
open LogicUnity.CrossRepo.WideCallbackFrontier (bareFan)
open LogicUnity.CrossRepo.WideCompletionWord (seed)

structure SingleExit (P : Pat) where
  code : Pat
  cut : EmptyCut code
  exact : Exact P code

theorem single_of_room {r n : ℕ} (G : Stage r)
    (past : Provenance G.base) (dry : past.book.Dry)
    (native : Source r past.tag) (empty : native.word=[]) (keep : native.prefix<+:past.entryPrefix)
    {P : Pat} (F : Room G.original)
    (run : Replay n P ((reheadIn G.base F).frozen G.q 0)) : Nonempty (SingleExit P) := by
  obtain ⟨Z⟩ := exhausted_to_native past dry native keep F G.q
  exact ⟨⟨Z.carrier.pattern,⟨r,Z.carrier,Z.adjacent,Z.word.trans empty,rfl⟩,
    of_replay (run.append Z.replay)⟩⟩

theorem early_single_exit {r h d s t : ℕ} {tag : Tag} {imm : Pat} {B D : Body h d}
    (source : ColdOrigin r B.prefix B.H.a s t tag imm)
    (N : Source r tag) (empty : N.word=[]) (keep : N.prefix<+:imm) (read : B.reads D) (zero : r=0) :
    Nonempty (SingleExit D.prefix) := by
  subst r
  cases source with
  | archived T base past dry form =>
    let G := Stage.archive T base 1 0
    let C := G.tile.chart.copy 0
    have pref : G.tile.chart.older<+:C.older := List.prefix_append ..
    obtain ⟨eq,atC⟩ := form.zero rfl
    obtain ⟨F,run⟩ := copied_early_reader_exact base C 1 0 G.u_eq G.v_eq G.parent_eq
      (G.older.trans pref) (G.frozen_in.trans pref) eq atC read
    exact single_of_room G past dry N empty keep F run

theorem actual_single_exit (L : WarmBareLeaf) : Nonempty (SingleExit L.code) := by
  by_cases zero : L.r=0
  · obtain ⟨s,t,tag,imm,source,_,_,N,word,keep⟩ := L.source.tile
    rw [←L.prefix_eq,←L.owner_eq] at source
    exact early_single_exit source N (word.trans L.blank) keep L.copy zero
  · obtain ⟨Q,E⟩ := actual_positive_exit L zero
    cases E with
    | returned G one past cold dry N empty keep R n run =>
      let V := returnedTile R.room
      let J : Callback (returnedBase R.room) 0 := PUnit.unit
      have peel : Exact (V.pattern 0) J.code := atom_exact V
      obtain ⟨W⟩ := dry_callback_reopens G R J
      have go := W.run
      rw [cold] at go
      obtain ⟨Z⟩ := single_of_room G past dry N empty keep W.room go
      exact ⟨⟨Z.code,Z.cut,(of_replay run).trans (peel.trans Z.exact)⟩⟩

noncomputable def exitOf (L : WarmBareLeaf) : SingleExit L.code :=
  Classical.choice (actual_single_exit L)

noncomputable def dryFan : Fan seed := bareFan.join (fun L=>exactFan (exitOf L).exact)

theorem seed_rank_iff_dry_exits {α : Ordinal.{0}} :
    HasRankRaw seed α ↔ (∀ L : WarmBareLeaf,Ranked (exitOf L).code) ∧
      α=⨆ L : WarmBareLeaf,value (exitOf L).code := by
  have equation : HasRankRaw seed α ↔
      (∀ L : WarmBareLeaf,Ranked L.code) ∧ α=⨆ L : WarmBareLeaf,value L.code :=
    bareFan.numeric
  rw [equation]
  have same (L : WarmBareLeaf) : Ranked L.code ↔ Ranked (exitOf L).code := by
    constructor
    · rintro ⟨β,h⟩; exact ⟨β,(exitOf L).exact.rank.mp h⟩
    · rintro ⟨β,h⟩; exact ⟨β,(exitOf L).exact.rank.mpr h⟩
  have values (ranks : ∀ L : WarmBareLeaf,Ranked L.code) (L : WarmBareLeaf) :
      value L.code=value (exitOf L).code :=
    (value_eq ((exitOf L).exact.rank.mp (value_rank (ranks L)))).symm
  constructor
  · rintro ⟨ranks,h⟩
    exact ⟨fun L=>(same L).mp (ranks L),by simpa only [values ranks] using h⟩
  · rintro ⟨r,h⟩
    have ranks := fun L=>(same L).mpr (r L)
    exact ⟨ranks,by simpa only [values ranks] using h⟩

end LogicUnity.CrossRepo.WideActualDryReturn

#print axioms LogicUnity.CrossRepo.WideActualDryReturn.actual_single_exit
#print axioms LogicUnity.CrossRepo.WideActualDryReturn.seed_rank_iff_dry_exits
