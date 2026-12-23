import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketCompiler
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun
set_option maxHeartbeats 1600000
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketTest
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Joint RoadCrossRoot.Walk RoadCrossRoot.Compose
open OmegaLinedSeeds BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open DotCrossRootCrossingOmega DotCrossRootCrossingOmegaCompiler DotCrossRootCrossingOmegaRun DotCrossRootJunkWord
open DotCrossRootLowBridge
open scoped Ordinal
private abbrev O := Ordinal.{0}

def B1 : Pat := [nodeRow 0 3,nodeRow 0 4]
def T1 : Row×ℕ := closeRow 3
theorem pkt1 : CrossingPacket B1 T1 := packetTest_sound (by decide)
theorem mstar_packet : packetOmega base (B1++[T1])=RoadCrossRoot.Calc.mstar := by decide
theorem H2_packet : packetOmega H2 (B1++[T1])=crossingOmega H2 := by decide
theorem mstar_packet_named : packetRead RoadCrossRoot.Calc.mstar=some base := by decide
theorem H2_packet_named : packetRead (crossingOmega H2)=some H2 := by decide

/-- Unlike the original fixed three-row block, this packet has
a high three-entry copy row and two extra ordinary leaves. -/
def B2 : Pat := [nodeRow 0 3,grow 3 4,nodeRow 0 5,nodeRow 0 6]
def T2 : Row×ℕ := ([0,1,2,3,4,7,8],3)
theorem pkt2 : CrossingPacket B2 T2 := packetTest_sound (by decide)
def P2 := packetOmega H2 (B2++[T2])
theorem other_packet_read : packetRead P2=some H2 := by decide
/-- No assertion that P2 is ranked in ZFC: if it is ranked, its
rank is forced, regardless of the complicated actual finite gains. -/
theorem other_packet_exact {x : O} (r : HasRankRaw P2 x) : x=ω+ω := by
  obtain ⟨b,rb,eq⟩ := packetOmega_ranked_exact H2_flat.valid pkt2 r
  have hc : canonical H2=H2 := canon_fixed H2_flat.stable
  rw [hc] at rb
  rw [eq,hasRankRaw_unique rb H2_rank]

#eval (packetName (clearName 16) 16 RoadCrossRoot.Calc.mstar).isSome
#eval (packetName (clearName 16) 16 (crossingOmega H2)).isSome
#eval (packetName (clearName 16) 16 P2).isSome
#eval (packetName (clearName 16) 16 (crossingOmega H2)).bind fun i=>(packetName (clearName 16) 16 P2).map fun j=>cmpE epsStep i j
#print axioms pkt1
#print axioms pkt2
#print axioms other_packet_read
#print axioms other_packet_exact
end LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketTest
