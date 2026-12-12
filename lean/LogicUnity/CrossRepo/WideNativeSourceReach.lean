import LogicUnity.CrossRepo.WideNativeRootSource
import LogicUnity.CrossRepo.WideStemSeedFrontier

/-! The warm source of a carrier is retained when the
archive word decreases. This narrows the early bare
prefix criterion to the two literal warm return origins. -/
namespace LogicUnity.CrossRepo.WideNativeSourceReach

open LogicUnity.CrossRepo.WideNativeRootSource

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead WideNativeEmptyDescent
open LogicUnity.CrossRepo.WideNativePortReduction WideNativeLeadOrigin WideNativeHeadReduction
open LogicUnity.CrossRepo.WideNativePortWarmLanding (Landing adjacent_landing carrier_limit)
open LogicUnity.CrossRepo.WideNativePortRecallDescent (descend_copies_with_stem open_last)
open LogicUnity.CrossRepo.WideNativePortRecallReplay (StemExtends)
open LogicUnity.CrossRepo.WideNativePortTile (header warm_numeric)
open LogicUnity.CrossRepo.WideNativePortXLink WideNativePortCold
open LogicUnity.CrossRepo.WideFirstXDrain WideNativeWordBudget RawLiteralReach
open LogicUnity.CrossRepo.WideNativeCompanionExit WideNativeWarmReduce
open LogicUnity.CrossRepo.WideHeaderMachine
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideNativeReachableHeads (warm_leaf_reaches drain_reaches)
open LogicUnity.CrossRepo.WideEarlyBodyOrigin
open LogicUnity.CrossRepo.WideWarmSweepSource
open LogicUnity.CrossRepo.WideStemForest WideStemCarrierPrint WideOuterHeadBody WideOuterHeadRank
open LogicUnity.CrossRepo.WideNativeRecallStair WideActualBareSeed

theorem warm_ranked_from_source {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ} (W : Landing C z)
    (adj : C.port=C.v+1)
    (rank : ∀ N : Carrier (2*r+1),N.port=N.v+1→N.word=z→StemExtends C N→
      CertifiedSource r N.before N.u N.v N.p N.word→Reaches W.chart.pattern N.pattern→Ranked N.pattern) :
    Ranked W.chart.pattern := by
  have all (j : WarmCalls (header W adj)) : Ranked j.2.1 := by
    obtain ⟨N,a,w,stem,src,k,run⟩ := leaf_replays_with_source W adj j
    exact replay_ranked run (rank N a w stem src ((warm_leaf_reaches W adj j).trans (replay_reaches run)))
  exact ⟨_,(warm_numeric W adj).mpr ⟨all,rfl⟩⟩

abbrev Previous {r : ℕ} (C : Carrier (2*r+1)) : Prop :=
  ∀ N : Carrier (2*r+1),N.port=N.v+1→StemExtends C N→Replaces N.word C.word→
    CertifiedSource r N.before N.u N.v N.p N.word→Reaches C.pattern N.pattern→Ranked N.pattern

theorem zero_from_source {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (z : List ℕ) (eq : C.word=z++[0]) (go : Previous C) : Ranked C.pattern := by
  apply ranked_openings (carrier_limit C)
  intro m
  let d := WideNativePortWarmLanding.copies m
  have e := C.opens m
  change E C.pattern (m+1)=some ((C.copy d).before++(C.copy d).band) at e
  rw [←C.copy_snoc,open_last C z eq] at e
  obtain ⟨U,a,w,depth,stem,run⟩ := descend_copies_with_stem (r:=r) z d C adj eq
  obtain ⟨W,finish⟩ := adjacent_landing U z a
  have route := run.append finish
  have warm := (Reaches.openAt (carrier_limit C) e).trans (replay_reaches route)
  refine ⟨_,e,replay_ranked route (warm_ranked_from_source W a ?_)⟩
  intro N aN wN sN src reached
  have smaller : Replaces N.word C.word := by
    rw [wN,eq]
    simpa only [List.append_nil] using Replaces.last z 0 [] (by simp)
  exact go N aN (stem.trans sN) smaller src (warm.trans reached)

theorem positive_from_source {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (z : List ℕ) (k : ℕ) (eq : C.word=z++[k+1]) (go : Previous C) : Ranked C.pattern := by
  apply ranked_openings (carrier_limit C)
  intro m
  obtain ⟨U,adjU,eqU,dU,stem,Q,e,replay⟩ := child_frame_with_stem C adj z k m eq
  let F := firstFrame U adjU z k
  have enters : Reaches C.pattern F.pattern :=
    (Reaches.openAt (carrier_limit C) e).trans (replay_reaches replay)
  refine ⟨Q,e,replay_ranked replay ?_⟩
  apply (xDrain_rank_iff k F).mpr
  intro x
  let T := tapeDrain k F (initialTape U adjU z k) x
  have perhaps := enters.trans (drain_reaches k F x)
  apply ranked_openings (xDrain k F x).is_limit
  intro l
  let cold := coldTape T l
  have opened := cold_physical T adjU l
  obtain ⟨W,finish⟩ := adjacent_landing U cold.word adjU
  have coldPath := Reaches.openAt (xDrain k F x).is_limit opened
  have warm := (perhaps.trans coldPath).trans (replay_reaches finish)
  refine ⟨_,opened,replay_ranked finish (warm_ranked_from_source W adjU ?_)⟩
  intro N aN wN sN src reached
  have smaller : Replaces N.word C.word := by
    rw [wN,←eqU]
    exact cold_smaller U adjU z k (eqU.trans eq) x l
  exact go N aN (stem.trans sN) smaller src (warm.trans reached)

theorem nonempty_from_source {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (nonempty : C.word≠[]) (go : Previous C) : Ranked C.pattern := by
  obtain ⟨w,k,eq⟩ : ∃ w k,C.word=w++[k] := by
    have fact : ∀ z : List ℕ,z≠[]→∃ w k,z=w++[k] := by
      intro z
      induction z using List.reverseRecOn with
      | nil => intro bad; exact (bad rfl).elim
      | append_singleton w k _ => intro _; exact ⟨w,k,rfl⟩
    exact fact C.word nonempty
  cases k with
  | zero => exact zero_from_source C adj w eq go
  | succ k => exact positive_from_source C adj w k eq go

def SourceBareTargets : Prop :=
  ∀ i : AllNativeCompanions,∀ r h (C : Carrier (2*r+1)),
    C.port=C.v+1→C.word=[]→LeadTrace C.before C.s C.t C.p h→
    CertifiedSource r C.before C.u C.v C.p C.word→Reaches i.2.2.1 C.pattern→
    ∀ B : Body h C.depth,Printed B C→B.prefix=C.before.dropLast→B.H.a=C.u→BarePrefixes B C.pattern

theorem carrier_from_source {i : AllNativeCompanions} {r h : ℕ} (all : SourceBareTargets) :
    ∀ C : Carrier (2*r+1),C.port=C.v+1→LeadTrace C.before C.s C.t C.p h→
      CertifiedSource r C.before C.u C.v C.p C.word→Reaches i.2.2.1 C.pattern→Ranked C.pattern := by
  apply induction_on_word (fun C : Carrier (2*r+1)=>C.word)
  intro C ih adj trace src path
  by_cases blank : C.word=[]
  · have valid := reaches_valid path (native_companion_valid i)
    obtain ⟨B,⟨T⟩,pre,owner⟩ := print_root C adj valid trace
    have targets := all i r h C adj blank trace src path B T pre owner
    apply ranked_openings (carrier_limit C)
    intro m
    obtain ⟨N,S,adjN,stair,Q,e,run⟩ := empty_with_stair C adj blank trace m
    have next := (Reaches.openAt (carrier_limit C) e).trans (replay_reaches run)
    obtain ⟨R⟩ := stair_prints T (Stair.step stair S.adj S.blank S.image)
    have shape := R.head_gate adjN
    have vp := reaches_valid next valid
    have qh : Ranked (marked B (.child R.focus 0 .nil)) :=
      (ranked_marked_iff_bare B _ (shape ▸ vp)).mpr
        (fun D read reached=>targets D read (next.trans (shape.symm ▸ reached)))
    exact ⟨Q,e,replay_ranked run (shape.symm ▸ qh)⟩
  · exact nonempty_from_source C adj blank (fun D a stem smaller typed next=>
      ih D smaller a (trace_preserved stem trace) typed (path.trans next))

private theorem odd_from_source {i : AllNativeCompanions} {n h : ℕ} (all : SourceBareTargets)
    (C : Carrier n) (odd : ∃ r,n=2*r+1) (adj : C.port=C.v+1)
    (trace : LeadTrace C.before C.s C.t C.p h) (src : CertifiedSource (n/2) C.before C.u C.v C.p C.word)
    (path : Reaches i.2.2.1 C.pattern) : Ranked C.pattern := by
  obtain ⟨r,eq⟩ := odd
  subst n
  exact carrier_from_source all C adj trace (by simpa only [show (2*r+1)/2=r by omega] using src) path

theorem seed_exact_warm_sources : Ranked WideCompletionWord.seed ↔ SourceBareTargets := by
  constructor
  · intro seedRank i r h C adj blank trace src path B print pre owner D read reaches
    exact (((native_companion_path i).trans path).trans reaches).ranked seedRank
  · intro all
    have companion (i : AllNativeCompanions) : Ranked i.2.2.1 := by
      let T := leafTerminal i.1.1
      let R := warm T.chart T.native i.1.2
      obtain ⟨C,adj,trace,src,k,run⟩ := leaf_has_ancestry_source R i.2.1 i.2.2
      exact replay_ranked run (odd_from_source all C T.native.oddIndex adj trace src (replay_reaches run))
    exact ⟨_,seed_native_companion_numeric.mpr ⟨companion,rfl⟩⟩

end LogicUnity.CrossRepo.WideNativeSourceReach

#print axioms LogicUnity.CrossRepo.WideNativeSourceReach.seed_exact_warm_sources
