import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaGeneral
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion RawRankCutCertificates
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- Deterministic literal evaluator, with deletions explicitly counted
as zero and actual complete M followed. There is no guessed branch,
bounded sampling of limit children or assumed termination. -/
def readNatRank : ℕ→Pat→Option ℕ
  | 0,_=>none
  | f+1,P=>match Raw.case P with
    | .zero=>some 0
    | .del=>readNatRank f P.dropLast
    | .successor=>(readNatRank f P.dropLast).map (·+1)
    | .M=>(M P).bind (readNatRank f)
    | .limit=>none

theorem readNatRank_sound : ∀ f {P n},readNatRank f P=some n→HasRankRaw P (n:O)
  | 0,_,_,h=>by cases h
  | f+1,P,n,h=>by
    rw [readNatRank] at h
    cases c : Raw.case P <;> rw [c] at h
    · obtain rfl := Option.some.inj h
      simpa using HasRankRaw.zero c
    · exact .del c (readNatRank_sound f h)
    · obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Nat.cast_succ]
      exact .succ c (readNatRank_sound f hk)
    · contradiction
    · obtain ⟨Q,e,run⟩ := Option.bind_eq_some_iff.mp h
      exact .trans c e (readNatRank_sound f run)

theorem readNatRank_settles {P : Pat} {x : O} (r : HasRankRaw P x) :
    ∀ D,P=base++D→Valid P→LeafHighBody D→
      ∃ (n N : ℕ),x=(n:O) ∧ ∀ f,N≤f→ readNatRank f P=some n := by
  induction r with
  | zero cl =>
    intro D e v h
    refine ⟨0,1,by simp,fun f hf=>?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
    rw [readNatRank,cl]
  | @del P a cl _ ih =>
    intro D e v h
    subst P
    have ne : D≠[] := by intro eq;subst D;simp [show Raw.case base=.zero by decide] at cl
    obtain ⟨E,s,he⟩ := leafHigh_drop ne h
    have run : rawStep (base++D) 0=some ((base++D).dropLast) := by rw [rawStep,cl];rfl
    obtain ⟨n,N,eq,done⟩ := ih E s (raw_call_valid v run) he
    refine ⟨n,N+1,eq,fun f hf=>?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
    rw [readNatRank,cl]
    exact done m (by omega)
  | @succ P a cl _ ih =>
    intro D e v h
    subst P
    have ne : D≠[] := by intro eq;subst D;simp [show Raw.case base=.zero by decide] at cl
    obtain ⟨E,s,he⟩ := leafHigh_drop ne h
    have run : rawStep (base++D) 0=some ((base++D).dropLast) := by rw [rawStep,cl];rfl
    obtain ⟨n,N,eq,done⟩ := ih E s (raw_call_valid v run) he
    refine ⟨n+1,N+1,by rw [eq,Nat.cast_succ],fun f hf=>?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
    rw [readNatRank,cl,done m (by omega)]
    rfl
  | @trans P Q a cl m _ ih =>
    intro D e v h
    subst P
    obtain ⟨E,s,he⟩ := leafHigh_M v h cl m
    have run : rawStep (base++D) 0=some Q := by rw [rawStep,cl];exact m
    obtain ⟨n,N,eq,done⟩ := ih E s (raw_call_valid v run) he
    refine ⟨n,N+1,eq,fun f hf=>?_⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
    rw [readNatRank,cl,m,Option.bind_some,done l (by omega)]
  | @lim P f q cl e rs ih =>
    intro D s v h
    subst P
    exact (leafHigh_no_limit v h cl).elim

theorem close_rank_data {H : Pat} (h : Valid H) {x : O} (r : HasRankRaw (close H) x) :
    ∃ (b : O) (k : ℕ),HasRankRaw (canonical H) b ∧
      HasRankRaw (base++shadowBody (canonical H)) (k:O) ∧ x=b+(k:O) := by
  have rr := (raw_rank_M_iff (close_case h) (close_M_any h)).mp r
  exact shadow_rank_finite (canon_valid h) (canonical_stable h) (canon_valid h) rr

theorem close_rank_data_of {H : Pat} (h : Valid H) {b : O} {k : ℕ}
    (r : HasRankRaw (canonical H) b) (s : HasRankRaw (base++shadowBody (canonical H)) (k:O)) :
    HasRankRaw (close H) (b+(k:O)) := by
  apply HasRankRaw.trans (close_case h) (close_M_any h)
  rw [shadow_inflate (canon_valid h)]
  exact add_isolated (canon_valid h) (canonical_stable h)
    (shadowBase_eq (canonical H) ▸ shadow_valid (valid_iff_syntax.mpr (by decide)) (canon_valid h))
    (shadowBody_high _).isolated r s

theorem close_rank_data_iff {H : Pat} (h : Valid H) :
    Ranked (close H) ↔ Ranked (canonical H) ∧ Ranked (base++shadowBody (canonical H)) := by
  constructor
  · rintro ⟨x,r⟩
    obtain ⟨b,k,rb,rk,_⟩ := close_rank_data h r
    exact ⟨⟨b,rb⟩,⟨_,rk⟩⟩
  · rintro ⟨⟨b,rb⟩,⟨x,rx⟩⟩
    have v : Valid (base++shadowBody (canonical H)) := shadowBase_eq (canonical H) ▸ shadow_valid (valid_iff_syntax.mpr (by decide)) (canon_valid h)
    obtain ⟨k,eq⟩ := leafHigh_rank_nat rx _ rfl v (shadowBody_high _)
    exact ⟨_,close_rank_data_of h rb (eq ▸ rx)⟩

#print axioms readNatRank_sound
#print axioms readNatRank_settles
#print axioms close_rank_data_iff
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
