import LogicUnity.CrossRepo.WideNativeRootSource
import LogicUnity.CrossRepo.WideNativeSourceReach
import LogicUnity.CrossRepo.WideStemForestBound

/-! The same warm-source criterion preserves any common
ordinal bound on the literal bare prefixes. -/
namespace LogicUnity.CrossRepo.WideWarmSourceBound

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
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves RawRankBound
open LogicUnity.CrossRepo.WideNativeReachableHeads (warm_leaf_reaches drain_reaches)
open LogicUnity.CrossRepo.WideEarlyBodyOrigin
open LogicUnity.CrossRepo.WideWarmSweepSource WideNativeSourceReach
open LogicUnity.CrossRepo.WideStemForest WideStemCarrierPrint WideOuterHeadBody WideOuterHeadRank
open LogicUnity.CrossRepo.WideNativeRecallStair WideActualBareSeed

theorem x_drain_bound {u v : ℕ} {β : Ordinal.{0}} :
    ∀ k (F : FirstXFrame u v k),
      (∀ x : Choices k,Bounded β (xDrain k F x).pattern)→Bounded β F.pattern
  | 0,_,all => all PUnit.unit
  | k+1,F,all => by
    apply bound_openings F.is_limit
    intro m
    obtain ⟨Q,e,run⟩ := F.E_then_M m
    exact ⟨Q,e,replay_bound run (x_drain_bound k (F.next m) (fun x=>all (m,x)))⟩

theorem warm_bound_from_source {β : Ordinal.{0}} {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ} (W : Landing C z)
    (adj : C.port=C.v+1)
    (rank : ∀ N : Carrier (2*r+1),N.port=N.v+1→N.word=z→StemExtends C N→
      CertifiedSource r N.before N.u N.v N.p N.word→Reaches W.chart.pattern N.pattern→Bounded β N.pattern) :
    Bounded β W.chart.pattern := by
  have all (j : WarmCalls (header W adj)) : Bounded β j.2.1 := by
    obtain ⟨N,a,w,stem,src,k,run⟩ := leaf_replays_with_source W adj j
    exact replay_bound run (rank N a w stem src ((warm_leaf_reaches W adj j).trans (replay_reaches run)))
  exact ⟨_,(warm_numeric W adj).mpr ⟨fun j=>(all j).ranked,rfl⟩,
    Ordinal.iSup_le (fun j=>(all j).value_le)⟩

abbrev Previous (β : Ordinal.{0}) {r : ℕ} (C : Carrier (2*r+1)) : Prop :=
  ∀ N : Carrier (2*r+1),N.port=N.v+1→StemExtends C N→Replaces N.word C.word→
    CertifiedSource r N.before N.u N.v N.p N.word→Reaches C.pattern N.pattern→Bounded β N.pattern

theorem zero_bound_from_source {β : Ordinal.{0}} {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (z : List ℕ) (eq : C.word=z++[0]) (go : Previous β C) : Bounded β C.pattern := by
  apply bound_openings (carrier_limit C)
  intro m
  let d := WideNativePortWarmLanding.copies m
  have e := C.opens m
  change E C.pattern (m+1)=some ((C.copy d).before++(C.copy d).band) at e
  rw [←C.copy_snoc,open_last C z eq] at e
  obtain ⟨U,a,w,depth,stem,run⟩ := descend_copies_with_stem (r:=r) z d C adj eq
  obtain ⟨W,finish⟩ := adjacent_landing U z a
  have route := run.append finish
  have warm := (Reaches.openAt (carrier_limit C) e).trans (replay_reaches route)
  refine ⟨_,e,replay_bound route (warm_bound_from_source W a ?_)⟩
  intro N aN wN sN src reached
  have smaller : Replaces N.word C.word := by
    rw [wN,eq]
    simpa only [List.append_nil] using Replaces.last z 0 [] (by simp)
  exact go N aN (stem.trans sN) smaller src (warm.trans reached)

theorem positive_bound_from_source {β : Ordinal.{0}} {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (z : List ℕ) (k : ℕ) (eq : C.word=z++[k+1]) (go : Previous β C) : Bounded β C.pattern := by
  apply bound_openings (carrier_limit C)
  intro m
  obtain ⟨U,adjU,eqU,dU,stem,Q,e,replay⟩ := child_frame_with_stem C adj z k m eq
  let F := firstFrame U adjU z k
  have enters : Reaches C.pattern F.pattern :=
    (Reaches.openAt (carrier_limit C) e).trans (replay_reaches replay)
  refine ⟨Q,e,replay_bound replay ?_⟩
  apply x_drain_bound k F
  intro x
  let T := tapeDrain k F (initialTape U adjU z k) x
  have perhaps := enters.trans (drain_reaches k F x)
  apply bound_openings (xDrain k F x).is_limit
  intro l
  let cold := coldTape T l
  have opened := cold_physical T adjU l
  obtain ⟨W,finish⟩ := adjacent_landing U cold.word adjU
  have coldPath := Reaches.openAt (xDrain k F x).is_limit opened
  have warm := (perhaps.trans coldPath).trans (replay_reaches finish)
  refine ⟨_,opened,replay_bound finish (warm_bound_from_source W adjU ?_)⟩
  intro N aN wN sN src reached
  have smaller : Replaces N.word C.word := by
    rw [wN,←eqU]
    exact cold_smaller U adjU z k (eqU.trans eq) x l
  exact go N aN (stem.trans sN) smaller src (warm.trans reached)

theorem nonempty_bound_from_source {β : Ordinal.{0}} {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (nonempty : C.word≠[]) (go : Previous β C) : Bounded β C.pattern := by
  obtain ⟨w,k,eq⟩ : ∃ w k,C.word=w++[k] := by
    have fact : ∀ z : List ℕ,z≠[]→∃ w k,z=w++[k] := by
      intro z
      induction z using List.reverseRecOn with
      | nil => intro bad; exact (bad rfl).elim
      | append_singleton w k _ => intro _; exact ⟨w,k,rfl⟩
    exact fact C.word nonempty
  cases k with
  | zero => exact zero_bound_from_source C adj w eq go
  | succ k => exact positive_bound_from_source C adj w k eq go

def SourceBareBounds (β : Ordinal.{0}) : Prop :=
  ∀ i : AllNativeCompanions,∀ r h (C : Carrier (2*r+1)),
    C.port=C.v+1→C.word=[]→LeadTrace C.before C.s C.t C.p h→
    CertifiedSource r C.before C.u C.v C.p C.word→Reaches i.2.2.1 C.pattern→
    ∀ B : Body h C.depth,Printed B C→B.prefix=C.before.dropLast→B.H.a=C.u→
      ∀ D : Body h C.depth,B.reads D→Reaches C.pattern D.prefix→Bounded β D.prefix

theorem carrier_bound_from_source {i : AllNativeCompanions} {β : Ordinal.{0}} {r h : ℕ} (all : SourceBareBounds β) :
    ∀ C : Carrier (2*r+1),C.port=C.v+1→LeadTrace C.before C.s C.t C.p h→
      CertifiedSource r C.before C.u C.v C.p C.word→Reaches i.2.2.1 C.pattern→Bounded β C.pattern := by
  apply induction_on_word (fun C : Carrier (2*r+1)=>C.word)
  intro C ih adj trace src path
  by_cases blank : C.word=[]
  · have valid := reaches_valid path (native_companion_valid i)
    obtain ⟨B,⟨T⟩,pre,owner⟩ := print_root C adj valid trace
    have targets := all i r h C adj blank trace src path B T pre owner
    apply bound_openings (carrier_limit C)
    intro m
    obtain ⟨N,S,adjN,stair,Q,e,run⟩ := empty_with_stair C adj blank trace m
    have next := (Reaches.openAt (carrier_limit C) e).trans (replay_reaches run)
    obtain ⟨R⟩ := stair_prints T (Stair.step stair S.adj S.blank S.image)
    have shape := R.head_gate adjN
    have vp := reaches_valid next valid
    have qh : Bounded β (marked B (.child R.focus 0 .nil)) :=
      bounded_marked B _ (shape ▸ vp)
        (fun D read reached=>targets D read (next.trans (shape.symm ▸ reached)))
    exact ⟨Q,e,replay_bound run (shape.symm ▸ qh)⟩
  · exact nonempty_bound_from_source C adj blank (fun D a stem smaller typed next=>
      ih D smaller a (trace_preserved stem trace) typed (path.trans next))

private theorem odd_bound_from_source {i : AllNativeCompanions} {β : Ordinal.{0}} {n h : ℕ} (all : SourceBareBounds β)
    (C : Carrier n) (odd : ∃ r,n=2*r+1) (adj : C.port=C.v+1)
    (trace : LeadTrace C.before C.s C.t C.p h) (src : CertifiedSource (n/2) C.before C.u C.v C.p C.word)
    (path : Reaches i.2.2.1 C.pattern) : Bounded β C.pattern := by
  obtain ⟨r,eq⟩ := odd
  subst n
  exact carrier_bound_from_source all C adj trace (by simpa only [show (2*r+1)/2=r by omega] using src) path

theorem seed_bound {β : Ordinal.{0}} (all : SourceBareBounds β) : Bounded β WideCompletionWord.seed := by
  have companion (i : AllNativeCompanions) : Bounded β i.2.2.1 := by
    let T := leafTerminal i.1.1
    let R := warm T.chart T.native i.1.2
    obtain ⟨C,adj,trace,src,k,run⟩ := leaf_has_ancestry_source R i.2.1 i.2.2
    exact replay_bound run (odd_bound_from_source all C T.native.oddIndex adj trace src (replay_reaches run))
  exact ⟨_,seed_native_companion_numeric.mpr ⟨fun i=>(companion i).ranked,rfl⟩,
    Ordinal.iSup_le (fun i=>(companion i).value_le)⟩

end LogicUnity.CrossRepo.WideWarmSourceBound
