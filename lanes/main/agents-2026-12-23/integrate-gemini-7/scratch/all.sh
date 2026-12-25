#!/bin/bash
cd "$(dirname "$0")"
P=Gemini; C=GeminiCrossRoot
./builds.sh a ${C}OmegaNonIsolatedGeneral ${P}WitnessForwardFiveD ${P}ClosureIBrokenSuitable ${P}SeedTransport
./builds.sh b ${P}ClosureEOmegaPowOmega ${P}ClosureEOmegaAddKTower ${P}MixedSeedPlaces
./builds.sh c ${C}ThirdCallExact ${C}ThirdTwoCalls ${P}RecoverMultiPoints
./builds.sh d ${C}OneCopy ${P}RankWideSideFiveRows ${P}TrackAInvObstructions
./builds.sh e ${P}TrackAInvSeparation ${C}CovECovAAgree
./builds.sh f ${C}EpsPhiOmegaPlusOne ${C}StandIns19
./builds.sh g ${C}OrdECallOut
