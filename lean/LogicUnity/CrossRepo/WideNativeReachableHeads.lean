import LogicUnity.CrossRepo.WideNativeHeadReduction
import LogicUnity.CrossRepo.RawLiteralReach

/-! Exact seed reduction to actual reachable head windows.
A proof of all raw traced heads would be false. Every
transition used here has its own literal reachability
witness, so the invalid raw examples are not required. -/
namespace LogicUnity.CrossRepo.WideNativeReachableHeads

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

theorem warm_leaf_reaches {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ}
    (W : Landing C z) (adj : C.port=C.v+1) (j : WarmCalls (header W adj)) :
    Reaches W.chart.pattern j.2.1 := by
  let L := launch (header W adj) j.1
  have fan : Reaches W.chart.pattern L.opened :=
    Reaches.openAt W.chart.is_limit L.openAt
  have first := fan.trans (replay_reaches L.replay)
  obtain ⟨S,path,endAt⟩ := j.2.2
  have last := path_reaches path
  obtain ⟨T,e⟩ := terminal_cert endAt
  rw [T.same,←e] at last
  exact first.trans last

theorem warm_ranked_reachable {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ} (W : Landing C z)
    (adj : C.port=C.v+1)
    (ranks : ∀ N : Carrier (2*r+1),N.port=N.v+1→N.word=z→StemExtends C N→
      Reaches W.chart.pattern N.pattern→Ranked N.pattern) : Ranked W.chart.pattern := by
  have all (j : WarmCalls (header W adj)) : Ranked j.2.1 := by
    obtain ⟨N,a,w,stem,k,run⟩ := leaf_replays_with_stem W adj j
    exact replay_ranked run (ranks N a w stem ((warm_leaf_reaches W adj j).trans (replay_reaches run)))
  exact ⟨_,(warm_numeric W adj).mpr ⟨all,rfl⟩⟩

theorem drain_reaches {u v : ℕ} :
    ∀ k (F : FirstXFrame u v k) (x : Choices k),Reaches F.pattern (xDrain k F x).pattern
  | 0,F,_ => .refl _
  | k+1,F,x => by
    obtain ⟨P,e,run⟩ := F.E_then_M x.1
    exact ((Reaches.openAt F.is_limit e).trans (replay_reaches run)).trans (drain_reaches k (F.next x.1) x.2)

abbrev Earlier {r : ℕ} (C : Carrier (2*r+1)) : Prop :=
  ∀ N : Carrier (2*r+1),N.port=N.v+1→StemExtends C N→Replaces N.word C.word→
    Reaches C.pattern N.pattern→Ranked N.pattern

theorem zero_last_reachable {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (z : List ℕ) (eq : C.word=z++[0]) (go : Earlier C) : Ranked C.pattern := by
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
  refine ⟨_,e,replay_ranked route (warm_ranked_reachable W a ?_)⟩
  intro N aN wN sN reached
  have smaller : Replaces N.word C.word := by
    rw [wN,eq]
    simpa only [List.append_nil] using Replaces.last z 0 [] (by simp)
  exact go N aN (stem.trans sN) smaller (warm.trans reached)

theorem positive_last_reachable {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (z : List ℕ) (k : ℕ) (eq : C.word=z++[k+1]) (go : Earlier C) : Ranked C.pattern := by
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
  refine ⟨_,opened,replay_ranked finish (warm_ranked_reachable W adjU ?_)⟩
  intro N aN wN sN reached
  have smaller : Replaces N.word C.word := by
    rw [wN,←eqU]
    exact cold_smaller U adjU z k (eqU.trans eq) x l
  exact go N aN (stem.trans sN) smaller (warm.trans reached)

theorem nonempty_reachable {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (nonempty : C.word≠[]) (go : Earlier C) : Ranked C.pattern := by
  obtain ⟨z,k,e⟩ : ∃ z k,C.word=z++[k] := by
    have fact : ∀ w : List ℕ,w≠[]→∃ z k,w=z++[k] := by
      intro w
      induction w using List.reverseRecOn with
      | nil => intro blank; exact (blank rfl).elim
      | append_singleton l k _ => intro _; exact ⟨l,k,rfl⟩
    exact fact C.word nonempty
  cases k with
  | zero => exact zero_last_reachable C adj z e go
  | succ k => exact positive_last_reachable C adj z k e go

def HeadsFrom (p : Pat) (r h : ℕ) : Prop :=
  ∀ C : Carrier (2*r+1),C.port=C.v+1→C.word=[]→LeadTrace C.before C.s C.t C.p h→
    Reaches p (headLimit C)→Ranked (headLimit C)

theorem carrier_from_reachable_heads {p : Pat} {r h : ℕ} (heads : HeadsFrom p r h)
    (C : Carrier (2*r+1)) (adj : C.port=C.v+1) (H : LeadTrace C.before C.s C.t C.p h)
    (start : Reaches p C.pattern) : Ranked C.pattern := by
  have all : ∀ N : Carrier (2*r+1),N.port=N.v+1→LeadTrace N.before N.s N.t N.p h→
      Reaches p N.pattern→Ranked N.pattern := by
    apply induction_on_word (fun N : Carrier (2*r+1)=>N.word)
      (fun N=>N.port=N.v+1→LeadTrace N.before N.s N.t N.p h→Reaches p N.pattern→Ranked N.pattern)
    intro N earlier adjacent trace reached
    by_cases blank : N.word=[]
    · apply ranked_openings (carrier_limit N)
      intro m
      obtain ⟨U,a,w,dep,t,Q,e,run⟩ := empty_to_head N adjacent blank trace m
      have next := (Reaches.openAt (carrier_limit N) e).trans (replay_reaches run)
      exact ⟨Q,e,replay_ranked run (heads U a w t (reached.trans next))⟩
    · exact nonempty_reachable N adjacent blank
        (fun U a stem less next=>earlier U less a (trace_preserved stem trace) (reached.trans next))
  exact all C adj H start

private theorem odd_from_reachable_heads {p : Pat} {n h : ℕ} (C : Carrier n) (odd : ∃ r,n=2*r+1)
    (adj : C.port=C.v+1) (H : LeadTrace C.before C.s C.t C.p h)
    (start : Reaches p C.pattern) (heads : ∀ r,HeadsFrom p r h) : Ranked C.pattern := by
  obtain ⟨r,e⟩ := odd
  subst n
  exact carrier_from_reachable_heads (heads r) C adj H start

def ActualHeads : Prop := ∀ i : AllNativeCompanions,∀ r h,HeadsFrom i.2.2.1 r h

theorem seed_iff_actual_heads : Ranked LogicUnity.CrossRepo.WideCompletionWord.seed ↔ ActualHeads := by
  constructor
  · rintro ⟨α,r⟩ i k h C adj word trace path
    exact path.ranked ((seed_native_companion_numeric.mp r).1 i)
  · intro heads
    have all (i : AllNativeCompanions) : Ranked i.2.2.1 := by
      let L := leafTerminal i.1.1
      let R := warm L.chart L.native i.1.2
      obtain ⟨K,adj,H,k,run⟩ := leaf_has_ancestry R i.2.1 i.2.2
      exact replay_ranked run (odd_from_reachable_heads K L.native.oddIndex adj H (replay_reaches run) (fun r=>heads i r _))
    exact ⟨_,seed_native_companion_numeric.mpr ⟨all,rfl⟩⟩

end LogicUnity.CrossRepo.WideNativeReachableHeads

#print axioms LogicUnity.CrossRepo.WideNativeReachableHeads.seed_iff_actual_heads
