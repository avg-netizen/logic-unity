import LogicUnity.CrossRepo.WideStemForestRank
import LogicUnity.CrossRepo.WideStemCarrierPrint
import LogicUnity.CrossRepo.WideActualBareSeed

/-! The whole empty recall ladder is now discharged
without a premise about a terminal capsule. Only copied
prefixes of the incoming empty carrier, cut before its
first row, need a separate rank argument. -/
namespace LogicUnity.CrossRepo.WideStemSeedFrontier

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideStemForest WideStemCarrierPrint
open LogicUnity.CrossRepo.WideOuterHeadBody WideOuterHeadRank
open LogicUnity.CrossRepo.WideNativeRecallStair WideNativeArchiveCarrier WideNativeEmptyLead
open LogicUnity.CrossRepo.WideNativePortWarmLanding (carrier_limit)
open LogicUnity.CrossRepo.WideNativePortReduction (ranked_openings replay_ranked)
open LogicUnity.CrossRepo.WideNativeReachableHeads (nonempty_reachable)
open LogicUnity.CrossRepo.WideNativeHeadReduction (trace_preserved)
open LogicUnity.CrossRepo.WideNativeCompanionExit WideNativeWarmReduce WideNativeLeadOrigin
open LogicUnity.CrossRepo.WideNativeWordBudget WideActualBareSeed
open LogicUnity.CrossRepo.RawLiteralReach RawMacroLeaves RawBLPWellFormed

def EarlyBareTargets : Prop :=
  ∀ i : AllNativeCompanions,∀ r h (C : Carrier (2*r+1)),
    C.port=C.v+1→C.word=[]→LeadTrace C.before C.s C.t C.p h→
    Reaches i.2.2.1 C.pattern→
    ∀ B : Body h C.depth,Printed B C→B.prefix=C.before.dropLast→B.H.a=C.u→BarePrefixes B C.pattern

theorem empty_ranked_from_early {i : AllNativeCompanions} {r h : ℕ} (all : EarlyBareTargets)
    (C : Carrier (2*r+1)) (adj : C.port=C.v+1) (blank : C.word=[])
    (trace : LeadTrace C.before C.s C.t C.p h) (path : Reaches i.2.2.1 C.pattern) :
    Ranked C.pattern := by
  have valid := reaches_valid path (native_companion_valid i)
  obtain ⟨B,⟨T⟩,pre,owner⟩ := print_root C adj valid trace
  have targets := all i r h C adj blank trace path B T pre owner
  apply ranked_openings (carrier_limit C)
  intro m
  obtain ⟨N,S,adjN,stair,Q,e,run⟩ := empty_with_stair C adj blank trace m
  have next := (Reaches.openAt (carrier_limit C) e).trans (replay_reaches run)
  have whole := Stair.step stair S.adj S.blank S.image
  obtain ⟨R⟩ := stair_prints T whole
  have shape := R.head_gate adjN
  have vp := reaches_valid next valid
  have qh : Ranked (marked B (.child R.focus 0 .nil)) :=
    (ranked_marked_iff_bare B _ (shape ▸ vp)).mpr
      (fun D read reached=>targets D read (next.trans (shape.symm ▸ reached)))
  exact ⟨Q,e,replay_ranked run (shape.symm ▸ qh)⟩

theorem carrier_ranked_from_early {i : AllNativeCompanions} {r h : ℕ} (all : EarlyBareTargets) :
    ∀ C : Carrier (2*r+1),C.port=C.v+1→LeadTrace C.before C.s C.t C.p h→
      Reaches i.2.2.1 C.pattern→Ranked C.pattern := by
  apply induction_on_word (fun C : Carrier (2*r+1)=>C.word)
  intro C ih adj trace seen
  by_cases blank : C.word=[]
  · exact empty_ranked_from_early all C adj blank trace seen
  · exact nonempty_reachable C adj blank (fun D a stem smaller path=>
      ih D smaller a (trace_preserved stem trace) (seen.trans path))

private theorem odd_from_early {i : AllNativeCompanions} {n h : ℕ} (all : EarlyBareTargets)
    (C : Carrier n) (odd : ∃ r,n=2*r+1) (adj : C.port=C.v+1)
    (trace : LeadTrace C.before C.s C.t C.p h) (path : Reaches i.2.2.1 C.pattern) : Ranked C.pattern := by
  obtain ⟨r,eq⟩ := odd
  subst n
  exact carrier_ranked_from_early all C adj trace path

theorem seed_exact_early_bare : Ranked WideCompletionWord.seed ↔ EarlyBareTargets := by
  constructor
  · intro seedRank i r h C adj blank trace path B printable pre owner D read reaches
    exact (((native_companion_path i).trans path).trans reaches).ranked seedRank
  · intro all
    have companion (i : AllNativeCompanions) : Ranked i.2.2.1 := by
      let T := leafTerminal i.1.1
      let R := warm T.chart T.native i.1.2
      obtain ⟨C,adj,trace,k,run⟩ := leaf_has_ancestry R i.2.1 i.2.2
      exact replay_ranked run (odd_from_early all C T.native.oddIndex adj trace (replay_reaches run))
    exact ⟨_,seed_native_companion_numeric.mpr ⟨companion,rfl⟩⟩

end LogicUnity.CrossRepo.WideStemSeedFrontier

#print axioms LogicUnity.CrossRepo.WideStemSeedFrontier.seed_exact_early_bare
