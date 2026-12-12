import LogicUnity.CrossRepo.WideActualLateReentry

/-! The seed's exact conditional rank can be computed
after the early and late reentry steps. All endpoints
are reached by the raw program, and neither kind of
reentry spends rank. -/
namespace LogicUnity.CrossRepo.WideActualReentryFrontier

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideWarmSourceSup
open LogicUnity.CrossRepo.WideActualLateReentry (Exit actual_positive_exit)
open LogicUnity.CrossRepo.WideWarmReentryFrontier (Frontier frontier_exists)
open LogicUnity.CrossRepo.WideCompletionWord (seed)
open LogicUnity.CrossRepo.WideNormalizationTrace RawMacroLeaves RawNumericLeaves RawLiteralReach

inductive Endpoint (L : WarmBareLeaf) : Pat→Prop
  | early (zero : L.r=0) {Q : Pat} : Frontier L Q→Endpoint L Q
  | late (pos : L.r≠0) {Q : Pat} : Exit L.code Q→Endpoint L Q

theorem Endpoint.replay {L : WarmBareLeaf} {Q : Pat} (E : Endpoint L Q) :
    ∃ n,Replay n L.code Q := by
  cases E with
  | early _ h => exact h.replay
  | late _ h => exact h.replay

theorem Endpoint.reached {L : WarmBareLeaf} {Q : Pat} (E : Endpoint L Q) :
    Reaches seed Q := by
  obtain ⟨_,p⟩ := E.replay
  exact L.path_from_seed.trans (replay_reaches p)

theorem exists_endpoint (L : WarmBareLeaf) : ∃ Q,Endpoint L Q := by
  by_cases h : L.r=0
  · obtain ⟨Q,E⟩ := frontier_exists L
    exact ⟨Q,.early h E⟩
  · obtain ⟨Q,E⟩ := actual_positive_exit L h
    exact ⟨Q,.late h E⟩

noncomputable def endCode (L : WarmBareLeaf) : Pat := Classical.choose (exists_endpoint L)

theorem endCode_endpoint (L : WarmBareLeaf) : Endpoint L (endCode L) := Classical.choose_spec (exists_endpoint L)

theorem seed_rank_iff_replayed {Q : WarmBareLeaf→Pat} {α : Ordinal.{0}}
    (replay : ∀ L,∃ n,Replay n L.code (Q L)) :
    HasRankRaw seed α ↔ (∀ L,Ranked (Q L)) ∧ α=⨆ L,value (Q L) := by
  have eq {β : Ordinal.{0}} (L : WarmBareLeaf) : HasRankRaw L.code β ↔ HasRankRaw (Q L) β := by
    obtain ⟨_,run⟩ := replay L
    exact run.rank_iff
  have ranks (L : WarmBareLeaf) : Ranked L.code ↔ Ranked (Q L) :=
    ⟨fun ⟨_,h⟩=>⟨_,(eq L).mp h⟩,fun ⟨_,h⟩=>⟨_,(eq L).mpr h⟩⟩
  have values (h : ∀ L : WarmBareLeaf,Ranked L.code) : bareSup=⨆ L,value (Q L) :=
    congrArg (fun f : WarmBareLeaf→Ordinal.{0}=>⨆ L,f L) (funext
      fun L=>(value_eq ((eq L).mp (value_rank (h L)))).symm)
  rw [seed_rank_iff_warm_sup]
  exact ⟨fun ⟨h,e⟩=>⟨fun L=>(ranks L).mp (h L),e.trans (values h)⟩,
    fun ⟨h,e⟩=>⟨fun L=>(ranks L).mpr (h L),e.trans (values (fun L=>(ranks L).mpr (h L))).symm⟩⟩

theorem seed_rank_iff_endCode {α : Ordinal.{0}} :
    HasRankRaw seed α ↔ (∀ L : WarmBareLeaf,Ranked (endCode L)) ∧ α=⨆ L,value (endCode L) :=
  seed_rank_iff_replayed (fun L=>(endCode_endpoint L).replay)

end LogicUnity.CrossRepo.WideActualReentryFrontier

#print axioms LogicUnity.CrossRepo.WideActualReentryFrontier.seed_rank_iff_endCode
