import LogicUnity.CrossRepo.WideNativeRootSource
import LogicUnity.CrossRepo.WideWarmSourceBound

/-! The exact rank, when defined, is the supremum of
the literal reachable bare warm-source ranks. No term
for the auxiliary recall budget appears in this formula. -/
namespace LogicUnity.CrossRepo.WideWarmSourceSup

open LogicUnity.CrossRepo.WideNativeRootSource

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideEarlyBodyOrigin
open LogicUnity.CrossRepo.WideNativeSourceReach WideWarmSourceBound WideWarmSweepSource
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead WideNativeCompanionExit
open LogicUnity.CrossRepo.WideStemCarrierPrint WideOuterHeadBody WideActualBareSeed
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves RawLiteralReach RawRankBound
open LogicUnity.CrossRepo.WideCompletionWord (seed)

structure WarmBareLeaf where
  i : AllNativeCompanions
  r : ℕ
  h : ℕ
  carrier : Carrier (2*r+1)
  adj : carrier.port=carrier.v+1
  blank : carrier.word=[]
  trace : LeadTrace carrier.before carrier.s carrier.t carrier.p h
  source : CertifiedSource r carrier.before carrier.u carrier.v carrier.p carrier.word
  reached : Reaches i.2.2.1 carrier.pattern
  body : Body h carrier.depth
  printed : Printed body carrier
  prefix_eq : body.prefix=carrier.before.dropLast
  owner_eq : body.H.a=carrier.u
  bare : Body h carrier.depth
  copy : body.reads bare
  path : Reaches carrier.pattern bare.prefix

def WarmBareLeaf.code (L : WarmBareLeaf) : Pat := L.bare.prefix

theorem WarmBareLeaf.path_from_seed (L : WarmBareLeaf) : Reaches seed L.code :=
  ((native_companion_path L.i).trans L.reached).trans L.path

noncomputable def bareSup : Ordinal.{0} := ⨆ L : WarmBareLeaf,value L.code

theorem source_bounds_iff {β : Ordinal.{0}} : SourceBareBounds β ↔ ∀ L : WarmBareLeaf,Bounded β L.code := by
  constructor
  · intro h L
    exact h L.i L.r L.h L.carrier L.adj L.blank L.trace L.source L.reached
      L.body L.printed L.prefix_eq L.owner_eq L.bare L.copy L.path
  · intro h i r h' C adj blank trace source seen B print pre owner D copy path
    exact h ⟨i,r,h',C,adj,blank,trace,source,seen,B,print,pre,owner,D,copy,path⟩

theorem bounded_iff_leaves {β : Ordinal.{0}} :
    Bounded β seed ↔ ∀ L : WarmBareLeaf,Bounded β L.code :=
  ⟨fun h L=>bound_on_path L.path_from_seed h,fun h=>seed_bound (source_bounds_iff.mpr h)⟩

theorem seed_rank_eq_bareSup {α : Ordinal.{0}} (h : HasRankRaw seed α) : α=bareSup := by
  have all := bounded_iff_leaves.mp ⟨α,h,le_rfl⟩
  have low : bareSup≤α := Ordinal.iSup_le (fun L=>(all L).value_le)
  have b : Bounded bareSup seed := bounded_iff_leaves.mpr (fun L=>
    ⟨_,value_rank (all L).ranked,Ordinal.le_iSup (fun T : WarmBareLeaf=>value T.code) L⟩)
  obtain ⟨γ,g,high⟩ := b
  rw [hasRankRaw_unique g h] at high
  exact le_antisymm high low

theorem seed_rank_iff_warm_sup {α : Ordinal.{0}} :
    HasRankRaw seed α ↔ (∀ L : WarmBareLeaf,Ranked L.code) ∧ α=bareSup := by
  constructor
  · intro h
    exact ⟨fun L=>L.path_from_seed.ranked ⟨α,h⟩,seed_rank_eq_bareSup h⟩
  · rintro ⟨r,rfl⟩
    obtain ⟨γ,g,_⟩ := (bounded_iff_leaves (β:=bareSup)).mpr (fun L=>
      ⟨_,value_rank (r L),Ordinal.le_iSup (fun T : WarmBareLeaf=>value T.code) L⟩)
    exact (seed_rank_eq_bareSup g) ▸ g

end LogicUnity.CrossRepo.WideWarmSourceSup

#print axioms LogicUnity.CrossRepo.WideWarmSourceSup.seed_rank_iff_warm_sup
