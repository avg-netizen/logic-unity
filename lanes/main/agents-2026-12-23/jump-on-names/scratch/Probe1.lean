import LogicUnity.CrossRepo.RoadCrossRootNamesOrdEJump
import LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace LogicUnity.CrossRepo.Probe1

open Ordinal
open LogicUnity.TrackA hiding phiOmega
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack
open BOPath.Above.Product hiding feed
open LogicUnity.CrossRepo.RoadCrossRoot
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Comp RoadCrossRoot.Open
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab RoadCrossRoot.Compose.EpsLow
open RoadCrossRoot.Compose.EpsZeta
open RoadCrossRoot.Calc.Gen
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open GeminiCrossRootFreeBaseVeblen
open Order (IsNormal IsSuccLimit)
open scoped Ordinal

private abbrev O := Ordinal.{0}

open GeminiCrossRootEpsTransfinite
#print offset
#check @offset_spec
#check @offset_next
#print TransfiniteVeblenCodeSem.nextOf
#check @fromBase_adv
#check @pre_eps
#check @pre_zero
#check @reached_of_inplace
#check @core_height
#check @InPlace.trans
#check @InPlace.linear
#check @initial_below
#check @inplace_complete
#check @ordered
#check @links_iff
#check @endpointE_sound
#check @endpointE_mono
#check @Block.next
#check @Block.prefix
#check @factor_block
#check @core_power
#check @support
#check @ceiling_block
#check @comparisonE
#check @rootAt
#check @stepEmit_complete
#check @QFits.closeK
#check @Fits.spare
#check @fed_inplace
#check @fed_rank
#check @Jumps.derivative
#check @Jumps.step
#check @Advances.feed_rank
#check @formOK
#check @under_height
#check @cone_any
#check @HasNameMulPow
#print HasNameMulPow
#check @RoadCrossRoot.CtoA.mul_pow_of_namesC
#check @RoadCrossRoot.Plain.PlainArith.sum_program
#check @RoadCrossRoot.Plain.PlainArith.total_search
#check @RoadCrossRoot.CtoA.beq_comp
#check @RoadCrossRoot.NOrdE.lt_iff
#check @RoadCrossRoot.NOrdE.ix
#check @RoadCrossRoot.CtoA.om_low
#check @RoadCrossRoot.Wide.height_index
#check @isName_iff
#check @OrdK.path
#check @c_stepEmit
#check @blockOk
#check @segK_place_dummy
end LogicUnity.CrossRepo.Probe1
