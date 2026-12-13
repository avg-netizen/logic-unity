import LogicUnity.CrossRepo.RawThreePairRelay

/-! The first higher cap in the literal four-pair
spine needs the extra live predecessor. Keeping
the same cap and receiving W8/W10 but changing the
older predecessor can insert a completion row. -/
namespace LogicUnity.CrossRepo.RawFourPairHigherControl
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawMacroLeaves RawCallOrder RawTransientClosure
open RawThreePairFirst

def early : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([2,3,5,6],1),
   ([2,3,6,7],1),([0,1,2,3,7,8],3),([0,1,2,3,7,8,9],3),
   ([3,7,9,10],1),([3,7,10,11],1),([0,1,2,7,11,12],3),
   ([0,1,2,3,7,11,12,13],4),([0,1,2,3,7,11,12,13,14],4),
   ([7,11,14,15],1),([0,1,2,11,15,16],3),
   ([0,1,2,3,11,15,16,17],4),([0,1,2,3,7,11,15,16,17,18],5)]

def earlyAlt : Pat :=
  (early.set 2 ([0,1,3,4],1)).set 7 ([0,1,3,8,9],2)

def higher : Row×ℕ := ([0,1,2,3,7,11,15,16,17,18,19],5)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem actual_first_prefix :
    (mChain 43 (Stages.startTape 4)).map (List.take 18)=some (early++[higher]) := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem actual_first_limit :
    (mChain 43 (Stages.startTape 4)).map (fun p=>(p.length,Raw.case p,p.getLast?))=
      some (66,.limit,some ([0,1,2,65,66,67],3)) := by decide

theorem higher_live_predecessor_controls :
    Valid (early++[higher]) ∧ Stable (early++[higher]) ∧
    Valid (earlyAlt++[higher]) ∧ Stable (earlyAlt++[higher]) ∧
    early.drop 8=earlyAlt.drop 8 ∧
    predecessor early 3=2 ∧ predecessor earlyAlt 3=1 ∧
    predecessor early 17=16 ∧ predecessor earlyAlt 17=16 := by
  exact ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide),
    valid_iff_syntax.mpr (by decide),stable_of_local (by decide),
    by decide,by decide,by decide,by decide,by decide⟩

def exactWrite : Pat :=
  [([11,15,16,17,18,19],3),([11,15,16,17,18,19,20],3),
   ([17,18,20,21],1),([17,18,21,22],1)]
def altCopied : Pat :=
  [([11,15,16,17,18,19],3),([11,15,17,19,20],2),
   ([17,18,20,21],1),([17,18,21,22],1)]
def altWrite : Pat :=
  [([11,15,16,17,18,19],3),([11,15,16,17,19,20],3),
   ([11,15,16,17,19,20,21],3),([17,18,21,22],1),([17,18,22,23],1)]

theorem changed_live_edge_adds_a_row :
    copied (early++[higher])=some (early++exactWrite) ∧
    M (early++[higher])=some (early++exactWrite) ∧
    copied (earlyAlt++[higher])=some (earlyAlt++altCopied) ∧
    M (earlyAlt++[higher])=some (earlyAlt++altWrite) ∧
    altWrite.length=altCopied.length+1 := by decide

#print axioms actual_first_prefix
#print axioms changed_live_edge_adds_a_row
end LogicUnity.CrossRepo.RawFourPairHigherControl
