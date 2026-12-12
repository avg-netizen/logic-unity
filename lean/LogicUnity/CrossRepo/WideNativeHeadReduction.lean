import LogicUnity.CrossRepo.WideNativeLeadOrigin

/-! Empty carriers that actually inherit a companion stem
reduce to single-head limits. The stem is preserved by the
nonempty payload descent, so the wide seed uses this narrower
target rather than the ranks of arbitrary empty carriers. -/
namespace LogicUnity.CrossRepo.WideNativeHeadReduction

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead WideNativeEmptyDescent
open LogicUnity.CrossRepo.WideNativePortReduction WideNativeLeadOrigin
open LogicUnity.CrossRepo.WideNativePortRecallReplay (StemExtends)
open LogicUnity.CrossRepo.WideNativePortWarmLanding (carrier_limit)
open LogicUnity.CrossRepo.WideNativeCompanionExit WideNativeWarmReduce
open LogicUnity.CrossRepo.WideNativeWordBudget RawMacroLeaves RawNumericLeaves

theorem trace_preserved {n h : ℕ} {C N : Carrier n} (T : StemExtends C N)
    (H : LeadTrace C.before C.s C.t C.p h) : LeadTrace N.before N.s N.t N.p h := by
  rw [T.s,T.t,T.p]
  exact H.extend T.retained

def Heads (r h : ℕ) : Prop :=
  ∀ C : Carrier (2*r+1),C.port=C.v+1→C.word=[]→
    LeadTrace C.before C.s C.t C.p h→Ranked (headLimit C)

theorem empty_from_heads {r h : ℕ} (heads : Heads r h) (C : Carrier (2*r+1))
    (adj : C.port=C.v+1) (empty : C.word=[]) (H : LeadTrace C.before C.s C.t C.p h) :
    Ranked C.pattern := by
  apply ranked_openings (carrier_limit C)
  intro m
  obtain ⟨N,a,w,d,t,Q,e,run⟩ := empty_to_head C adj empty H m
  exact ⟨Q,e,replay_ranked run (heads N a w t)⟩

theorem carrier_from_heads {r h : ℕ} (heads : Heads r h) (C : Carrier (2*r+1))
    (adj : C.port=C.v+1) (H : LeadTrace C.before C.s C.t C.p h) :
    Ranked C.pattern := by
  have all : ∀ C : Carrier (2*r+1),C.port=C.v+1→LeadTrace C.before C.s C.t C.p h→Ranked C.pattern := by
    apply induction_on_word (fun K : Carrier (2*r+1)=>K.word)
      (fun K=>K.port=K.v+1→LeadTrace K.before K.s K.t K.p h→Ranked K.pattern)
    intro K earlier adjacent trace
    by_cases blank : K.word=[]
    · exact empty_from_heads heads K adjacent blank trace
    · exact nonempty_ranked_with_stem K adjacent blank
        (fun N a stem less=>earlier N less a (trace_preserved stem trace))
  exact all C adj H

private theorem odd_from_heads {n h : ℕ} (C : Carrier n) (odd : ∃ r,n=2*r+1)
    (adj : C.port=C.v+1) (H : LeadTrace C.before C.s C.t C.p h) (heads : ∀ r,Heads r h) :
    Ranked C.pattern := by
  obtain ⟨r,e⟩ := odd
  subst n
  exact carrier_from_heads (heads r) C adj H

theorem seed_of_heads (heads : ∀ r h,Heads r h) : Ranked LogicUnity.CrossRepo.WideCompletionWord.seed := by
  have all (i : AllNativeCompanions) : Ranked i.2.2.1 := by
    let L := leafTerminal i.1.1
    let R := warm L.chart L.native i.1.2
    obtain ⟨K,adj,H,k,run⟩ := leaf_has_ancestry R i.2.1 i.2.2
    exact replay_ranked run (odd_from_heads K L.native.oddIndex adj H (fun r=>heads r _))
  exact ⟨_,seed_native_companion_numeric.mpr ⟨all,rfl⟩⟩

end LogicUnity.CrossRepo.WideNativeHeadReduction

#print axioms LogicUnity.CrossRepo.WideNativeHeadReduction.carrier_from_heads
#print axioms LogicUnity.CrossRepo.WideNativeHeadReduction.seed_of_heads
