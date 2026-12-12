import LogicUnity.CrossRepo.WideActualHeaderRoot
import LogicUnity.CrossRepo.WideSingleFrozen

/-! An actual warm leaf comes from an active caller of
word zero, so its saved producer band has exactly one
word. The entire new return is rank-constant up to the
older book. Only that genuinely older book can introduce
distinct remaining callback obligations. -/
namespace LogicUnity.CrossRepo.WideOneWordRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideHeaderTicket WideHeaderRoom WideHeaderDryRead WideHeaderTileEntry
open LogicUnity.CrossRepo.WideCallerBookFan
open LogicUnity.CrossRepo.WideFrozenFan WideSingleFrozen
open LogicUnity.CrossRepo.WideLateTileReturn WideLateProducerRoom WideProducerStage
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmFan
open LogicUnity.CrossRepo.WideEarlyBodyOrigin WideEarlyBareRead WideWarmSweepSource
open LogicUnity.CrossRepo.WideOuterHeadBody WideWarmSourceSup WideActualLateReentry
open LogicUnity.CrossRepo.WideActualHeaderRoot WideNormalizationTrace RawRankFan RawExactRoute
open LogicUnity.CrossRepo.RawLiteralReach RawNumericLeaves RawMacroLeaves
open LogicUnity.CrossRepo.WideCallbackFrontier (bareFan)
open LogicUnity.CrossRepo.WideCompletionWord (seed)

structure BeforeBook {r : ℕ} (G : Stage r) (P : Pat) where
  code : Pat
  route : Exact P code
  shell : Shell G.base code
  retained : G.original.chart.older<+:shell.before

theorem singleton_reopened {r : ℕ} (G : Stage r) (one : G.q=1) (F : Room G.original) :
    Nonempty (BeforeBook G ((reheadIn G.base F).frozen G.q G.t)) := by
  let U := reheadIn G.base F
  let B := reheadIn_base G.base F
  obtain ⟨S⟩ := unique_frozen G.t U B F.stable
  have keep : G.base.beforeCompanion<+:F.prefixRows := by
    have a : G.base.beforeCompanion<+:G.original.chart.older := by
      rw [G.original.stamp.shape,G.base.shape]
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    exact a.trans F.keep
  have flow : Exact (U.frozen G.q G.t) S.exit := by rw [one]; exact S.exact
  exact ⟨⟨_,flow,liftShell S.shell keep,F.keep.trans S.shell.keep⟩⟩

def BeforeBook.prepend {r : ℕ} {G : Stage r} {P Q : Pat} (F : BeforeBook G Q) (K : Exact P Q) :
    BeforeBook G P := ⟨F.code,K.trans F.route,F.shell,F.retained⟩

def BeforeBook.book {r : ℕ} {G : Stage r} {P : Pat} (F : BeforeBook G P) (proof : Provenance G.base) :
    CallFrame proof.book F.code :=
  CallFrame.ofShell F.shell (proof.book.extend proof.kept F.retained)

theorem returned_zero_to_book {r : ℕ} (G : Stage r) (one : G.q=1) (R : ProducerRoom G.tile) :
    Nonempty (BeforeBook G ((returnedTile R.room).pattern 0)) := by
  let P := returnedTile R.room
  let J : Callback (returnedBase R.room) 0 := PUnit.unit
  have zero : Exact (P.pattern 0) J.code := atom_exact P
  obtain ⟨W⟩ := dry_callback_reopens G R J
  obtain ⟨Z⟩ := singleton_reopened G one W.room
  exact ⟨Z.prepend (zero.trans (of_replay W.run))⟩

theorem early_zero_to_book {h d : ℕ} {B D : Body h d} (G : Stage 0) (one : G.q=1)
    (source : SiteBody B.prefix B.H.a 0 (G.tile.chart.copy 0).site) (read : B.reads D) :
    Nonempty (BeforeBook G D.prefix) := by
  let C := G.tile.chart.copy 0
  have old : G.tile.chart.older<+:C.older := List.prefix_append ..
  obtain ⟨cut,a⟩ := source.zero rfl
  obtain ⟨R,run⟩ := copied_early_reader_exact G.base C G.q G.t G.u_eq G.v_eq G.parent_eq
    (G.older.trans old) (G.frozen_in.trans old) cut a read
  obtain ⟨S⟩ := singleton_reopened G one R
  exact ⟨S.prepend (of_replay run)⟩

theorem early_leaf_to_book {r h d s t : ℕ} {tag : Tag} {imm : Pat} {B D : Body h d}
    (source : TileOrigin r B.prefix B.H.a 0 s t tag imm) (zero : r=0) (read : B.reads D) :
    ∃ (G : Stage 0) (proof : Provenance G.base),Nonempty (BeforeBook G D.prefix) := by
  subst r
  cases source with
  | initial => omega
  | archived T B prior t h =>
    exact ⟨.archive T B 1 t,prior,early_zero_to_book (.archive T B 1 t) rfl h read⟩

noncomputable def end_book {r : ℕ} {G : Stage r} {P : Pat} (F : BeforeBook G P)
    (proof : Provenance G.base) : TerminalFan P := by
  let Z := bookFan (F.book proof)
  exact ⟨(exactFan F.route).join (fun _=>Z.fan),fun i=>by
    obtain ⟨U,_⟩ := Z.calls i.2
    exact .tagged proof.tag U⟩

theorem actual_leaf_via_one (L : WarmBareLeaf) : Nonempty (TerminalFan L.code) := by
  by_cases z : L.r=0
  · obtain ⟨s,t,tag,imm,old,_,_,_⟩ := L.source.tile
    rw [←L.prefix_eq,←L.owner_eq] at old
    obtain ⟨G,prior,⟨F⟩⟩ := early_leaf_to_book old.origin z L.copy
    exact ⟨end_book F prior⟩
  · obtain ⟨_,S⟩ := actual_positive_exit L z
    cases S with
    | returned G one prior _ _ _ _ _ R n run =>
      obtain ⟨F⟩ := returned_zero_to_book G one R
      exact ⟨end_book (F.prepend (of_replay run)) prior⟩

noncomputable def seedFan : Fan seed :=
  bareFan.join (fun L=>(Classical.choice (actual_leaf_via_one L)).fan)

theorem seed_rank_iff_one_word_roots {α : Ordinal.{0}} :
    HasRankRaw seed α ↔
      (∀ i : seedFan.I,Ranked (seedFan.code i)) ∧ α=⨆ i : seedFan.I,value (seedFan.code i) :=
  seedFan.numeric

end LogicUnity.CrossRepo.WideOneWordRoot

#print axioms LogicUnity.CrossRepo.WideOneWordRoot.seed_rank_iff_one_word_roots
