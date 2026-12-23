import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun
set_option maxHeartbeats 1600000
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmegaExec
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawRankCutCertificates
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Joint RoadCrossRoot.Walk RoadCrossRoot.Compose
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open OmegaLinedSeeds Trial
open DotCrossRootCrossingOmega DotCrossRootCrossingOmegaCompiler DotCrossRootCrossingOmegaRun DotCrossRootJunkWord DotCrossRootZetaNames DotCrossRootIterEpsLibrary
open scoped Ordinal

def runClose2 := closeName (clearName 16) 16 (close H2)
def runClose3 := closeName (clearName 16) 16 (close H3)
def runOmega := crossOmegaName (clearName 16) 16 (crossingOmega H2)
def runMstar := crossOmegaName (clearName 16) 16 RoadCrossRoot.Calc.mstar
#eval runClose2.isSome
#eval runClose3.isSome
#eval runOmega.isSome
#eval runMstar.isSome
#eval runClose2.bind fun i=>runClose3.map fun j=>cmpE epsStep i j
theorem exact_cmp {i j : CutAddr}
    (a : runClose2=some i) (b : runClose3=some j) :
    cmpE epsStep i j=.lt := by
  have rs : ∀ {P i},Low P→clearName 16 P=some i→∃ x,HasRankRaw P x∧denotesE epsStep i x := by
    intro P i l h
    obtain ⟨_,x,r,d⟩ := clearName_sound h
    exact ⟨x,r,d⟩
  have l2 : Low (close H2) := by
    have o := LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon omega5.val
    have e : omega5.repr=ω+5 := by rw [omega5,NONote.repr_add,DotCrossRootCrossingOmegaRun.omega_repr,nat_repr];norm_num
    change omega5.repr<ε₀ at o
    rw [e] at o
    exact ⟨_,equal_rank_distinguished.2.2.1,(o.trans (a_lt_zeta 1)).trans (denotesE_lt epsilon_jump zetaAddr_sound)⟩
  have l3 : Low (close H3) := by
    have o := LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon omega6.val
    have e : omega6.repr=ω+6 := by rw [omega6,NONote.repr_add,DotCrossRootCrossingOmegaRun.omega_repr,nat_repr];norm_num
    change omega6.repr<ε₀ at o
    rw [e] at o
    exact ⟨_,equal_rank_distinguished.2.2.2.1,(o.trans (a_lt_zeta 1)).trans (denotesE_lt epsilon_jump zetaAddr_sound)⟩
  obtain ⟨x,hx,dx⟩ := closeName_sound rs l2 a
  obtain ⟨y,hy,dy⟩ := closeName_sound rs l3 b
  rw [hasRankRaw_unique hx equal_rank_distinguished.2.2.1] at dx
  rw [hasRankRaw_unique hy equal_rank_distinguished.2.2.2.1] at dy
  exact (cmpE_spec epsilon_jump dx dy).eq_lt.mpr equal_rank_distinguished.2.2.2.2

#print axioms exact_cmp
end LogicUnity.CrossRepo.DotCrossRootCrossingOmegaExec
