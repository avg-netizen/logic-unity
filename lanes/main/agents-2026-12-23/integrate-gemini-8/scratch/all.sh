#!/bin/bash
# all.sh: one guarded official build per group, in this order
cd "$(dirname "$0")"; P=GeminiRecover
./builds.sh a ${P}AppCoinc ${P}CompCoinc ${P}TwoCodeSingleEdge ${P}AppCompTowerCoinc ${P}AppPrefixCancel
./builds.sh b ${P}BandSeparatedPowers ${P}SelfAppSemigroup ${P}TowerMonoid
./builds.sh c ${P}AtlasSix ${P}LowerBand
./builds.sh d ${P}UpperBandParity ${P}ScalingEmbedLift ${P}ScalingEmbedTwo
./builds.sh e ${P}MuBandSeven ${P}R5BandSeven ${P}R6BandSeven ${P}BandThreeSeven
./builds.sh f ${P}ThirdBand ${P}ThirdBandEven ${P}BarrierBand
./builds.sh g ${P}MuBandEight ${P}R5BandEight
./builds.sh h ${P}FifthBandNine
