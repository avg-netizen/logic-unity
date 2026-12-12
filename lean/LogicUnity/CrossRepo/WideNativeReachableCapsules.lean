import LogicUnity.CrossRepo.WideNativeReachableHeads
import LogicUnity.CrossRepo.WideNativeCapsuleCountdown

/-! The reachable frontier can be narrowed again: every
empty exit carries an actual capsule, whose trailing rows
strictly count down. Only the reachable older head targets
after that phase need ranks. -/
namespace LogicUnity.CrossRepo.WideNativeReachableCapsules

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead WideNativeEmptyDescent
open LogicUnity.CrossRepo.WideNativeHeadCapsule WideNativeCapsulePhase WideNativeCapsuleCountdown
open LogicUnity.CrossRepo.WideNativeReachableHeads WideNativePortReduction
open LogicUnity.CrossRepo.WideNativeHeadReduction WideNativeLeadOrigin
open LogicUnity.CrossRepo.WideNativePortWarmLanding (carrier_limit)
open LogicUnity.CrossRepo.WideNativeWordBudget RawLiteralReach
open LogicUnity.CrossRepo.WideNativeCompanionExit WideNativeWarmReduce
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves

def TargetsFrom (p : Pat) (h : ℕ) : Prop :=
  ∀ d (F : Phase h d),Reaches p (headTarget F)→Ranked (headTarget F)

theorem phase_from_reachable_targets {p : Pat} {h d : ℕ} (targets : TargetsFrom p h) :
    ∀ q (F : Phase h d),Reaches p (F.pattern q)→Ranked (F.pattern q)
  | 0,F,reach => ranked_openings (F.is_limit 0) (fun m=>by
    obtain ⟨A,e,run⟩ := zero_child F m
    have path := (reach.trans (Reaches.openAt (F.is_limit 0) e)).trans (replay_reaches run)
    exact ⟨A,e,replay_ranked run (targets _ _ path)⟩)
  | q+1,F,reach => ranked_openings (F.is_limit (q+1)) (fun m=>by
    obtain ⟨A,e,run⟩ := positive_child F q m
    have path := (reach.trans (Reaches.openAt (F.is_limit (q+1)) e)).trans (replay_reaches run)
    exact ⟨A,e,replay_ranked run (phase_from_reachable_targets targets q _ path)⟩)

theorem capsule_from_reachable_targets {p : Pat} {n h : ℕ} (targets : TargetsFrom p h)
    {C : Carrier n} (adj : C.port=C.v+1) (S : Capsule C h) (reach : Reaches p (headLimit C)) :
    Ranked (headLimit C) := by
  apply ranked_openings (head_is_limit C)
  intro m
  obtain ⟨F,Q,e,run⟩ := capsule_fan adj S m
  have path := (reach.trans (Reaches.openAt (head_is_limit C) e)).trans (replay_reaches run)
  exact ⟨Q,e,replay_ranked run (phase_from_reachable_targets targets _ F path)⟩

theorem carrier_from_reachable_targets {p : Pat} {r h : ℕ} (targets : TargetsFrom p h)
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
      obtain ⟨U,a,w,dep,t,⟨S⟩,Q,e,run⟩ := empty_to_capsule N adjacent blank trace m
      have next := (Reaches.openAt (carrier_limit N) e).trans (replay_reaches run)
      exact ⟨Q,e,replay_ranked run (capsule_from_reachable_targets targets a S (reached.trans next))⟩
    · exact nonempty_reachable N adjacent blank
        (fun U a stem less next=>earlier U less a (trace_preserved stem trace) (reached.trans next))
  exact all C adj H start

private theorem odd_from_targets {p : Pat} {n h : ℕ} (C : Carrier n) (odd : ∃ r,n=2*r+1)
    (adj : C.port=C.v+1) (H : LeadTrace C.before C.s C.t C.p h)
    (start : Reaches p C.pattern) (targets : TargetsFrom p h) : Ranked C.pattern := by
  obtain ⟨r,e⟩ := odd
  subst n
  exact carrier_from_reachable_targets targets C adj H start

def ActualOlderTargets : Prop := ∀ i : AllNativeCompanions,∀ h,TargetsFrom i.2.2.1 h

theorem seed_iff_older_targets : Ranked LogicUnity.CrossRepo.WideCompletionWord.seed ↔ ActualOlderTargets := by
  constructor
  · rintro ⟨α,r⟩ i h d F path
    exact path.ranked ((seed_native_companion_numeric.mp r).1 i)
  · intro targets
    have all (i : AllNativeCompanions) : Ranked i.2.2.1 := by
      let L := leafTerminal i.1.1
      let R := warm L.chart L.native i.1.2
      obtain ⟨K,adj,H,k,run⟩ := leaf_has_ancestry R i.2.1 i.2.2
      exact replay_ranked run (odd_from_targets K L.native.oddIndex adj H (replay_reaches run) (targets i _))
    exact ⟨_,seed_native_companion_numeric.mpr ⟨all,rfl⟩⟩

end LogicUnity.CrossRepo.WideNativeReachableCapsules

#print axioms LogicUnity.CrossRepo.WideNativeReachableCapsules.seed_iff_older_targets
