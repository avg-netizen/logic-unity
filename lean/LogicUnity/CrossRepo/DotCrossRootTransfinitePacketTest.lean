import LogicUnity.CrossRepo.DotCrossRootTransfinitePacketNative
import LogicUnity.CrossRepo.DotCrossRootTransfinitePacketCompiler
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketTest
import R1Calculator.Ordinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootTransfinitePacketTest
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawRankCutCertificates
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Joint RoadCrossRoot.Walk RoadCrossRoot.Compose
open OmegaLinedSeeds BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open DotCrossRootCrossingOmega DotCrossRootCrossingOmegaCompiler DotCrossRootCrossingOmegaRun DotCrossRootCrossingOmegaPacketTest DotCrossRootJunkWord
open DotCrossRootTransfinitePacket
open scoped Ordinal
private abbrev O := Ordinal.{0}

def A : Pat := [nodeRow 0 3,nodeRow 3 4]
theorem a : PrefixBody A := ⟨H2_flat.valid,H2_flat.stable,.inl (isolatedOK_iff.mp (by decide))⟩
theorem aCert : PrefixCert A := .inl (isolatedOK_iff.mp (by decide))
def B : Pat := prePacket A B1 T1
def P := packetOmega base B

theorem aNative : NativeOnly A := by
  intro r m
  simp [A] at m
  rcases m with rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨3,rfl⟩

theorem P_rank : HasRankRaw P (ω*ω) := by
  have r := nativePreClose_rank FlatAny.root (stable_of_local (by decide) : Stable base)
      a aNative (HasRankRaw.zero (by decide) : HasRankRaw base 0) H2_rank
  change HasRankRaw P (0+max 1 ω*ω) at r
  rwa [zero_add,max_eq_right one_lt_omega0.le] at r

theorem readP : prePacketReadAt 16 P A.length=some (base,A) := by decide
#eval (prePacketNameAt (clearName 16) 16 P A.length).isSome
#eval (packetName (clearName 16) 16 (crossingOmega H2)).bind fun i=>
  (prePacketNameAt (clearName 16) 16 P A.length).map fun j=>cmpE epsStep i j
def omegaSquare := DotCrossRootCrossingOmegaRun.omegaNote*DotCrossRootCrossingOmegaRun.omegaNote
theorem omegaSquare_endpoint : R1Calculator.endpoint omegaSquare.val=(omegaSquare+NONote.ofNat 2).val := by decide
theorem omegaSquare_inside : R1Calculator.intervalCheck omegaSquare (omegaSquare+NONote.ofNat 2)=true := by decide
theorem omegaSquare_outside : R1Calculator.intervalCheck omegaSquare (omegaSquare+NONote.ofNat 3)=false := by decide
#print axioms nativePreClose_rank
#print axioms P_rank
#print axioms readP
#print axioms omegaSquare_endpoint
#print axioms omegaSquare_inside
#print axioms omegaSquare_outside
end LogicUnity.CrossRepo.DotCrossRootTransfinitePacketTest
