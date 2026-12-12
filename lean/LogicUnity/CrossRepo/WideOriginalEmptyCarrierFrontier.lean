import LogicUnity.CrossRepo.WideOneWordRoot
import LogicUnity.CrossRepo.WideNativeRootDecode

/-! The saved source of an actual bare leaf is the source
of its own empty native carrier. After the complete older
book, decode that source in the new caller's room. All
remaining obligations are literal empty carriers, not
arbitrary hooks or native payloads of unbounded word size. -/
namespace LogicUnity.CrossRepo.WideOriginalEmptyCarrierFrontier

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideWarmSourceSup WideActualLateReentry WideNativeRootSource WideNativeRootDecode
open LogicUnity.CrossRepo.WideEarlyBodyOrigin WideOuterHeadBody WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideCallerBookFan WideProducerStage WideOneWordRoot
open LogicUnity.CrossRepo.WideHeaderTicket (Tag Provenance)
open LogicUnity.CrossRepo.WideNormalizationTrace RawExactRoute RawRankFan RawRankBound RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideCallbackFrontier (bareFan)
open LogicUnity.CrossRepo.WideCompletionWord (seed)

structure EmptyCut (P : Pat) where
  r : ℕ
  C : Carrier (2*r+1)
  adjacent : C.port=C.v+1
  blank : C.word=[]
  shape : P=C.pattern

structure EmptyFan (P : Pat) where
  fan : Fan P
  exits : ∀ i,Nonempty (EmptyCut (fan.code i))

def EmptyFan.prepend {P Q : Pat} (F : EmptyFan Q) (K : Exact P Q) : EmptyFan P :=
  ⟨(exactFan K).join (fun _=>F.fan),fun i=>F.exits i.2⟩

theorem native_empty_calls {r : ℕ} {G : Stage r} {P : Pat} (F : BeforeBook G P)
    (prior : Provenance G.base) (native : Source r prior.tag)
    (empty : native.word=[]) (kept : native.prefix<+:prior.entryPrefix) : Nonempty (EmptyFan P) := by
  let K := bookFan (F.book prior)
  have one (i : K.fan.I) : Nonempty (EmptyFan (K.fan.code i)) := by
    obtain ⟨D,keeps⟩ := K.calls i
    have past : native.prefix<+:D.before :=
      kept.trans (prior.entryKept.trans (F.retained.trans keeps))
    obtain ⟨R⟩ := decode_original native D past
    exact ⟨⟨single R.replay,fun _=>⟨⟨r,R.carrier,R.adjacent,R.word.trans empty,rfl⟩⟩⟩⟩
  let J := fun i : K.fan.I=>Classical.choice (one i)
  let Z : EmptyFan F.code := ⟨K.fan.join (fun i=>(J i).fan),fun k=>(J k.1).exits k.2⟩
  exact ⟨Z.prepend F.route⟩

theorem native_empty_early {r h d s t : ℕ} {tag : Tag} {imm : Pat} {B D : Body h d}
    (source : TileOrigin r B.prefix B.H.a 0 s t tag imm)
    (N : Source r tag) (empty : N.word=[]) (old : N.prefix<+:imm)
    (zero : r=0) (read : B.reads D) :
    Nonempty (EmptyFan D.prefix) := by
  subst r
  cases source with
  | initial => omega
  | archived T B history t h =>
    obtain ⟨F⟩ := early_zero_to_book (.archive T B 1 t) rfl h read
    exact native_empty_calls F history N empty old

theorem empty_leaf_frontier (L : WarmBareLeaf) : Nonempty (EmptyFan L.code) := by
  by_cases zero : L.r=0
  · obtain ⟨s,t,tag,imm,origin,row,older,native,word,kept⟩ := L.source.tile
    rw [←L.prefix_eq,←L.owner_eq] at origin
    exact native_empty_early origin native (word.trans L.blank) kept zero L.copy
  · obtain ⟨_,E⟩ := actual_positive_exit L zero
    cases E with
    | returned G one history native empty kept R n run =>
      obtain ⟨F⟩ := returned_zero_to_book G one R
      obtain ⟨Z⟩ := native_empty_calls F history native empty kept
      exact ⟨Z.prepend (of_replay run)⟩

noncomputable def leafFan (L : WarmBareLeaf) : EmptyFan L.code :=
  Classical.choice (empty_leaf_frontier L)

noncomputable def fullEmptyFrontier : EmptyFan seed :=
  ⟨bareFan.join (fun L=>(leafFan L).fan),fun i=>(leafFan i.1).exits i.2⟩

theorem seed_rank_iff_reentered_empty {α : Ordinal.{0}} :
    HasRankRaw seed α ↔ (∀ i : fullEmptyFrontier.fan.I,Ranked (fullEmptyFrontier.fan.code i)) ∧
      α=⨆ i : fullEmptyFrontier.fan.I,value (fullEmptyFrontier.fan.code i) :=
  fullEmptyFrontier.fan.numeric

end LogicUnity.CrossRepo.WideOriginalEmptyCarrierFrontier

#print axioms LogicUnity.CrossRepo.WideOriginalEmptyCarrierFrontier.seed_rank_iff_reentered_empty
