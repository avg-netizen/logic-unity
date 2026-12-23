import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRead
import LogicUnity.CrossRepo.DotCrossRootLowBridgeRun
import R1Calculator.Ordinal
set_option maxHeartbeats 1600000
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawRankCutCertificates
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Joint OmegaLinedSeeds
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open DotCrossRootCrossingOmega DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

def H2 : Pat := base++[nodeRow 0 3,nodeRow 3 4]
def H3 : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 4 5]
theorem H2_flat : Flat H2 2 := readFast_sound 8 (by decide)
theorem H3_flat : Flat H3 3 := readFast_sound 8 (by decide)
def oneNote := NONote.ofNat 1
def omegaNote : NONote := pow oneNote
theorem omega_repr : omegaNote.repr=(ω:O) := DotCrossRootLowBridgeRun.omega_repr

theorem H2_rank : HasRankRaw H2 ω := by
  have h := rawNote_exact H2_flat.valid ((noMOK_iff _ H2_flat.valid).mp (by decide))
  rw [show rawNote H2=omegaNote by decide,omega_repr] at h
  exact h
theorem H3_rank : HasRankRaw H3 ω := by
  have h := rawNote_exact H3_flat.valid ((noMOK_iff _ H3_flat.valid).mp (by decide))
  rw [show rawNote H3=omegaNote by decide,omega_repr] at h
  exact h

/-- Two equally ranked pure stable hosts acquire strictly different
ranks after the very same literal three-row closing operation. The
count in the shadow theorem cannot be replaced by the host rank. -/
theorem equal_rank_distinguished :
    HasRankRaw H2 ω ∧ HasRankRaw H3 ω ∧
    HasRankRaw (close H2) (ω+5) ∧ HasRankRaw (close H3) (ω+6) ∧ (ω+5:O)<ω+6 := by
  refine ⟨H2_rank,H3_rank,?_,?_,?_⟩
  · simpa [show ((2+3:ℕ):O)=5 by norm_num] using close_rank H2_flat H2_rank
  · simpa [show ((3+3:ℕ):O)=6 by norm_num] using close_rank H3_flat H3_rank
  · exact add_lt_add_right (by norm_num : (5:O)<6) ω

theorem no_rank_only_close :
    ¬∃ F : O→O,∀ (H : Pat) (k : ℕ) (x : O),DotCrossRootCrossingOmega.Flat H k→HasRankRaw H x→HasRankRaw (close H) (F x) := by
  rintro ⟨F,h⟩
  obtain ⟨_,_,a,b,c⟩ := equal_rank_distinguished
  have e := hasRankRaw_unique (h H2 2 ω H2_flat H2_rank) a
  have d := hasRankRaw_unique (h H3 3 ω H3_flat H3_rank) b
  exact c.ne (e.symm.trans d)

theorem crossingOmegaH2_rank : HasRankRaw (crossingOmega H2) (ω+ω) :=
  crossingOmega_rank H2_flat H2_rank
theorem fast8 : readFast 10 (DotCrossRootCrossingOmega.iter base 8)=some 765 := by decide
theorem child8 : HasRankRaw (DotCrossRootCrossingOmega.iter base 8) (765:O) := by
  simpa [DotCrossRootCrossingOmega.gain,show (3*(2^8-1):ℕ)=765 by decide] using
    iter_rank DotCrossRootCrossingOmega.Flat.root (HasRankRaw.zero (by decide) : HasRankRaw base 0) 8

def omega5 := omegaNote+NONote.ofNat 5
def omega6 := omegaNote+NONote.ofNat 6
def omega2 := omegaNote+omegaNote

theorem omega_endpoint : R1Calculator.endpoint omegaNote.val=(omegaNote+oneNote).val := by decide
theorem omega_inside : R1Calculator.intervalCheck omegaNote (omegaNote+oneNote)=true := by decide
theorem omega_outside : R1Calculator.intervalCheck omegaNote (omegaNote+oneNote+oneNote)=false := by decide
theorem omega5_endpoint : R1Calculator.endpoint omega5.val=omega5.val := by decide
theorem omega5_outside : R1Calculator.intervalCheck omega5 omega6=false := by decide
theorem omega6_endpoint : R1Calculator.endpoint omega6.val=omega6.val := by decide
theorem omega6_outside : R1Calculator.intervalCheck omega6 (omega6+oneNote)=false := by decide
theorem omega2_endpoint : R1Calculator.endpoint omega2.val=(omega2+oneNote).val := by decide
theorem omega2_outside : R1Calculator.intervalCheck omega2 (omega2+oneNote+oneNote)=false := by decide
theorem finite3_endpoint : R1Calculator.endpoint (NONote.ofNat 3).val=(NONote.ofNat 3).val := by decide
theorem finite9_endpoint : R1Calculator.endpoint (NONote.ofNat 9).val=(NONote.ofNat 9).val := by decide
theorem finite45_endpoint : R1Calculator.endpoint (NONote.ofNat 45).val=(NONote.ofNat 45).val := by decide
theorem finite765_endpoint : R1Calculator.endpoint (NONote.ofNat 765).val=(NONote.ofNat 765).val := by decide
theorem finite765_outside : R1Calculator.intervalCheck (NONote.ofNat 765) (NONote.ofNat 766)=false := by decide
#print axioms no_rank_only_close
#print axioms equal_rank_distinguished
#print axioms crossingOmegaH2_rank
#print axioms fast8
#print axioms child8
#print axioms omega_endpoint
#print axioms omega5_endpoint
#print axioms omega6_endpoint
#print axioms omega2_endpoint
#print axioms finite3_endpoint
#print axioms finite9_endpoint
#print axioms finite45_endpoint
#print axioms finite765_endpoint
#print axioms finite765_outside
end LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun
