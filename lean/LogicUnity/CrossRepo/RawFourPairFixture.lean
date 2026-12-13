import LogicUnity.CrossRepo.RawOpeningCertificate

namespace LogicUnity.CrossRepo.RawFourPairFixture
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawThreePairFirst RawBLPWellFormed
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawOpeningCertificate
set_option maxRecDepth 15000

private def k4_0 : Pat := Stages.startTape 4

private def k4_1 : Pat := k4_0.dropLast++[([0,1,2,3,7,8],3),([0,1,2,3,7,8,9],3),([3,7,9,10],1),([3,7,10,11],1),([3,7,11,12],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_1 : mChain 1 k4_0=some k4_1 := by
  have h := Stages.grow (H:=k4_0.take 2) (L:=[0, 1]) (b:=2) (c:=3) (j:=0) (q:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_0=.M ∧ M k4_0=some k4_1 from h)

private def k4_2 : Pat := k4_1.dropLast++[([0,1,2,7,11,12],3),([0,1,2,3,7,11,12,13],4),([0,1,2,3,7,11,12,13,14],4),([7,11,14,15],1),([7,11,15,16],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_2 : mChain 1 k4_1=some k4_2 := by
  have h := Stages.grow (H:=k4_1.take 6) (L:=[0, 1, 2]) (b:=3) (c:=7) (j:=1) (q:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_1=.M ∧ M k4_1=some k4_2 from h)

private def k4_3 : Pat := k4_2.dropLast++[([0,1,2,11,15,16],3),([0,1,2,3,11,15,16,17],4),([0,1,2,3,7,11,15,16,17,18],5),([0,1,2,3,7,11,15,16,17,18,19],5),([11,15,19,20],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_3 : mChain 1 k4_2=some k4_3 := by
  have h := Stages.grow (H:=k4_2.take 10) (L:=[0, 1, 2, 3]) (b:=7) (c:=11) (j:=2) (q:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_2=.M ∧ M k4_2=some k4_3 from h)

private def k4_4 : Pat := k4_3.dropLast++[([0,1,2,15,19,20],3),([0,1,2,3,15,19,20,21],4),([0,1,2,3,7,15,19,20,21,22],5),([0,1,2,3,7,11,15,19,20,21,22,23],6),([0,1,2,3,7,11,15,19,20,21,22,23,24],6)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_4 : mChain 1 k4_3=some k4_4 := by
  have h := Stages.grow (H:=k4_3.take 14) (L:=[0, 1, 2, 3, 7]) (b:=11) (c:=15) (j:=3) (q:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_3=.M ∧ M k4_3=some k4_4 from h)

private def k4_5 : Pat := k4_4.dropLast++[([15,19,20,22,23,24],3),([15,19,20,21,22,23,24,25],4),([15,19,20,21,22,23,24,25,26],4),([22,23,26,27],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_5 : mChain 1 k4_4=some k4_5 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private theorem chain_4_5 : mChain 5 (Stages.startTape 4)=some k4_5 := (mChain_concat (mChain_concat (mChain_concat (mChain_concat check_4_1 check_4_2) check_4_3) check_4_4) check_4_5)

private def k4_6 : Pat := k4_5.dropLast++[([15,19,20,23,26,27],3),([15,19,20,21,23,26,27,28],4),([15,19,20,21,22,23,26,27,28,29],5),([15,19,20,21,22,23,26,27,28,29,30],5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_6 : mChain 1 k4_5=some k4_6 := by
  have h := Stages.grow (H:=k4_5.take 22) (L:=[15, 19, 20, 21]) (b:=22) (c:=23) (j:=2) (q:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_5=.M ∧ M k4_5=some k4_6 from h)

private def k4_7 : Pat := k4_6.dropLast++[([0,1,2,3,7,11,23,26,27,28,29,30],6)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_7 : mChain 1 k4_6=some k4_7 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_8 : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),
    ([2,3,5,6],1),([2,3,6,7],1),([0,1,2,3,7,8],3),([0,1,2,3,7,8,9],3),
    ([3,7,9,10],1),([3,7,10,11],1),([0,1,2,7,11,12],3),([0,1,2,3,7,11,12,13],4),
    ([0,1,2,3,7,11,12,13,14],4),([7,11,14,15],1),([0,1,2,11,15,16],3),([0,1,2,3,11,15,16,17],4),
    ([0,1,2,3,7,11,15,16,17,18],5),([0,1,2,3,7,11,15,16,17,18,19],5),([0,1,2,15,19,20],3),([0,1,2,3,15,19,20,21],4),
    ([0,1,2,3,7,15,19,20,21,22],5),([0,1,2,3,7,11,15,19,20,21,22,23],6),([15,19,20,22,23,24],3),([15,19,20,21,22,23,24,25],4),
    ([15,19,20,21,22,23,24,25,26],4),([15,19,20,23,26,27],3),([15,19,20,21,23,26,27,28],4),([15,19,20,21,22,23,26,27,28,29],5),
    ([23,26,27,28,29,30],3),([23,26,27,28,29,30,31],3),([28,29,31,32],1),([28,29,32,33],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_8 : mChain 1 k4_7=some k4_8 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_9 : Pat := k4_8.dropLast++[([23,26,27,29,32,33],3),([23,26,27,28,29,32,33,34],4),([23,26,27,28,29,32,33,34,35],4),([29,32,35,36],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_9 : mChain 1 k4_8=some k4_9 := by
  have h := Stages.grow (H:=k4_8.take 28) (L:=[23, 26, 27]) (b:=28) (c:=29) (j:=1) (q:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_8=.M ∧ M k4_8=some k4_9 from h)

private def k4_10 : Pat := k4_9.dropLast++[([23,26,27,32,35,36],3),([23,26,27,28,32,35,36,37],4),([23,26,27,28,29,32,35,36,37,38],5),([23,26,27,28,29,32,35,36,37,38,39],5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_10 : mChain 1 k4_9=some k4_10 := by
  have h := Stages.grow (H:=k4_9.take 31) (L:=[23, 26, 27, 28]) (b:=29) (c:=32) (j:=2) (q:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_9=.M ∧ M k4_9=some k4_10 from h)

private theorem chain_4_10 : mChain 10 (Stages.startTape 4)=some k4_10 := (mChain_concat (mChain_concat (mChain_concat (mChain_concat (mChain_concat chain_4_5 check_4_6) check_4_7) check_4_8) check_4_9) check_4_10)

private def k4_11 : Pat := k4_10.dropLast++[([32,35,36,37,38,39],3),([32,35,36,37,38,39,40],3),([37,38,40,41],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_11 : mChain 1 k4_10=some k4_11 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_12 : Pat := k4_11.dropLast++[([32,35,36,38,40,41],3),([32,35,36,37,38,40,41,42],4),([32,35,36,37,38,40,41,42,43],4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_12 : mChain 1 k4_11=some k4_12 := by
  have h := Stages.grow (H:=k4_11.take 37) (L:=[32, 35, 36]) (b:=37) (c:=38) (j:=1) (q:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_11=.M ∧ M k4_11=some k4_12 from h)

private def k4_13 : Pat := k4_12.dropLast++[([23,26,27,28,29,38,40,41,42,43],5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_13 : mChain 1 k4_12=some k4_13 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_14 : Pat := k4_13.dropLast++[([15,19,20,21,22,38,40,41,42,43],5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_14 : mChain 1 k4_13=some k4_14 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_15 : Pat := k4_14.dropLast++[([0,1,2,3,7,38,40,41,42,43],5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_15 : mChain 1 k4_14=some k4_15 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private theorem chain_4_15 : mChain 15 (Stages.startTape 4)=some k4_15 := (mChain_concat (mChain_concat (mChain_concat (mChain_concat (mChain_concat chain_4_10 check_4_11) check_4_12) check_4_13) check_4_14) check_4_15)

private def k4_16 : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),
    ([2,3,5,6],1),([2,3,6,7],1),([0,1,2,3,7,8],3),([0,1,2,3,7,8,9],3),
    ([3,7,9,10],1),([3,7,10,11],1),([0,1,2,7,11,12],3),([0,1,2,3,7,11,12,13],4),
    ([0,1,2,3,7,11,12,13,14],4),([7,11,14,15],1),([0,1,2,11,15,16],3),([0,1,2,3,11,15,16,17],4),
    ([0,1,2,3,7,11,15,16,17,18],5),([0,1,2,3,7,11,15,16,17,18,19],5),([0,1,2,15,19,20],3),([0,1,2,3,15,19,20,21],4),
    ([0,1,2,3,7,15,19,20,21,22],5),([0,1,2,3,7,11,15,19,20,21,22,23],6),([15,19,20,22,23,24],3),([15,19,20,21,22,23,24,25],4),
    ([15,19,20,21,22,23,24,25,26],4),([15,19,20,23,26,27],3),([15,19,20,21,23,26,27,28],4),([15,19,20,21,22,23,26,27,28,29],5),
    ([23,26,27,28,29,30],3),([23,26,27,28,29,30,31],3),([28,29,31,32],1),([23,26,27,29,32,33],3),
    ([23,26,27,28,29,32,33,34],4),([23,26,27,28,29,32,33,34,35],4),([23,26,27,32,35,36],3),([23,26,27,28,32,35,36,37],4),
    ([23,26,27,28,29,32,35,36,37,38],5),([32,35,36,37,38,39],3),([32,35,36,37,38,39,40],3),([32,35,36,38,40,41],3),
    ([32,35,36,37,38,40,41,42],4),([38,40,41,42,43],2),([41,42,43,44],1),([41,42,44,45],1),
    ([41,42,45,46],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_16 : mChain 1 k4_15=some k4_16 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_17 : Pat := k4_16.dropLast++[([38,40,41,42,45,46],3),([38,40,41,42,45,46,47],3),([42,45,47,48],1),([42,45,48,49],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_17 : mChain 1 k4_16=some k4_17 := by
  have h := Stages.grow (H:=k4_16.take 41) (L:=[38, 40]) (b:=41) (c:=42) (j:=0) (q:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_16=.M ∧ M k4_16=some k4_17 from h)

private def k4_18 : Pat := k4_17.dropLast++[([38,40,41,45,48,49],3),([38,40,41,42,45,48,49,50],4),([38,40,41,42,45,48,49,50,51],4),([45,48,51,52],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_18 : mChain 1 k4_17=some k4_18 := by
  have h := Stages.grow (H:=k4_17.take 44) (L:=[38, 40, 41]) (b:=42) (c:=45) (j:=1) (q:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_17=.M ∧ M k4_17=some k4_18 from h)

private def k4_19 : Pat := k4_18.dropLast++[([38,40,41,48,51,52],3),([38,40,41,42,48,51,52,53],4),([38,40,41,42,45,48,51,52,53,54],5),([38,40,41,42,45,48,51,52,53,54,55],5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_19 : mChain 1 k4_18=some k4_19 := by
  have h := Stages.grow (H:=k4_18.take 47) (L:=[38, 40, 41, 42]) (b:=45) (c:=48) (j:=2) (q:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_18=.M ∧ M k4_18=some k4_19 from h)

private def k4_20 : Pat := k4_19.dropLast++[([48,51,52,53,54,55],3),([48,51,52,53,54,55,56],3),([53,54,56,57],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_20 : mChain 1 k4_19=some k4_20 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private theorem chain_4_20 : mChain 20 (Stages.startTape 4)=some k4_20 := (mChain_concat (mChain_concat (mChain_concat (mChain_concat (mChain_concat chain_4_15 check_4_16) check_4_17) check_4_18) check_4_19) check_4_20)

private def k4_21 : Pat := k4_20.dropLast++[([48,51,52,54,56,57],3),([48,51,52,53,54,56,57,58],4),([48,51,52,53,54,56,57,58,59],4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_21 : mChain 1 k4_20=some k4_21 := by
  have h := Stages.grow (H:=k4_20.take 53) (L:=[48, 51, 52]) (b:=53) (c:=54) (j:=1) (q:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_20=.M ∧ M k4_20=some k4_21 from h)

private def k4_22 : Pat := k4_21.dropLast++[([38,40,41,42,45,54,56,57,58,59],5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_22 : mChain 1 k4_21=some k4_22 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_23 : Pat := k4_22.dropLast++[([54,56,57,58,59],2),([57,58,59,60],1),([57,58,60,61],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_23 : mChain 1 k4_22=some k4_23 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_24 : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),
    ([2,3,5,6],1),([2,3,6,7],1),([0,1,2,3,7,8],3),([0,1,2,3,7,8,9],3),
    ([3,7,9,10],1),([3,7,10,11],1),([0,1,2,7,11,12],3),([0,1,2,3,7,11,12,13],4),
    ([0,1,2,3,7,11,12,13,14],4),([7,11,14,15],1),([0,1,2,11,15,16],3),([0,1,2,3,11,15,16,17],4),
    ([0,1,2,3,7,11,15,16,17,18],5),([0,1,2,3,7,11,15,16,17,18,19],5),([0,1,2,15,19,20],3),([0,1,2,3,15,19,20,21],4),
    ([0,1,2,3,7,15,19,20,21,22],5),([0,1,2,3,7,11,15,19,20,21,22,23],6),([15,19,20,22,23,24],3),([15,19,20,21,22,23,24,25],4),
    ([15,19,20,21,22,23,24,25,26],4),([15,19,20,23,26,27],3),([15,19,20,21,23,26,27,28],4),([15,19,20,21,22,23,26,27,28,29],5),
    ([23,26,27,28,29,30],3),([23,26,27,28,29,30,31],3),([28,29,31,32],1),([23,26,27,29,32,33],3),
    ([23,26,27,28,29,32,33,34],4),([23,26,27,28,29,32,33,34,35],4),([23,26,27,32,35,36],3),([23,26,27,28,32,35,36,37],4),
    ([23,26,27,28,29,32,35,36,37,38],5),([32,35,36,37,38,39],3),([32,35,36,37,38,39,40],3),([32,35,36,38,40,41],3),
    ([32,35,36,37,38,40,41,42],4),([38,40,41,42,43],2),([41,42,43,44],1),([41,42,44,45],1),
    ([38,40,41,42,45,46],3),([38,40,41,42,45,46,47],3),([42,45,47,48],1),([38,40,41,45,48,49],3),
    ([38,40,41,42,45,48,49,50],4),([38,40,41,42,45,48,49,50,51],4),([38,40,41,48,51,52],3),([38,40,41,42,48,51,52,53],4),
    ([38,40,41,42,45,48,51,52,53,54],5),([48,51,52,53,54,55],3),([48,51,52,53,54,55,56],3),([48,51,52,54,56,57],3),
    ([48,51,52,53,54,56,57,58],4),([54,56,57,58,59],2),([57,58,59,60],1),([54,56,57,58,60,61],3),
    ([54,56,57,58,60,61,62],3),([58,60,62,63],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_24 : mChain 1 k4_23=some k4_24 := by
  have h := Stages.grow (H:=k4_23.take 57) (L:=[54, 56]) (b:=57) (c:=58) (j:=0) (q:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_23=.M ∧ M k4_23=some k4_24 from h)

private def k4_25 : Pat := k4_24.dropLast++[([54,56,57,60,62,63],3),([54,56,57,58,60,62,63,64],4),([54,56,57,58,60,62,63,64,65],4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_25 : mChain 1 k4_24=some k4_25 := by
  have h := Stages.grow (H:=k4_24.take 59) (L:=[54, 56, 57]) (b:=58) (c:=60) (j:=1) (q:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_24=.M ∧ M k4_24=some k4_25 from h)

private theorem chain_4_25 : mChain 25 (Stages.startTape 4)=some k4_25 := (mChain_concat (mChain_concat (mChain_concat (mChain_concat (mChain_concat chain_4_20 check_4_21) check_4_22) check_4_23) check_4_24) check_4_25)

private def k4_26 : Pat := k4_25.dropLast++[([60,62,63,64,65],2),([63,64,65,66],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_26 : mChain 1 k4_25=some k4_26 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_27 : Pat := k4_26.dropLast++[([60,62,63,64,65,66],3),([60,62,63,64,65,66,67],3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_27 : mChain 1 k4_26=some k4_27 := by
  have h := Stages.grow (H:=k4_26.take 63) (L:=[60, 62]) (b:=63) (c:=64) (j:=0) (q:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact one (show Raw.case k4_26=.M ∧ M k4_26=some k4_27 from h)

private def k4_28 : Pat := k4_27.dropLast++[([54,56,57,58,64,65,66,67],4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_28 : mChain 1 k4_27=some k4_28 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_29 : Pat := k4_28.dropLast++[([48,51,52,53,64,65,66,67],4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_29 : mChain 1 k4_28=some k4_29 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_30 : Pat := k4_29.dropLast++[([38,40,41,42,64,65,66,67],4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_30 : mChain 1 k4_29=some k4_30 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private theorem chain_4_30 : mChain 30 (Stages.startTape 4)=some k4_30 := (mChain_concat (mChain_concat (mChain_concat (mChain_concat (mChain_concat chain_4_25 check_4_26) check_4_27) check_4_28) check_4_29) check_4_30)

private def k4_31 : Pat := k4_30.dropLast++[([32,35,36,37,64,65,66,67],4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_31 : mChain 1 k4_30=some k4_31 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_32 : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),
    ([2,3,5,6],1),([2,3,6,7],1),([0,1,2,3,7,8],3),([0,1,2,3,7,8,9],3),
    ([3,7,9,10],1),([3,7,10,11],1),([0,1,2,7,11,12],3),([0,1,2,3,7,11,12,13],4),
    ([0,1,2,3,7,11,12,13,14],4),([7,11,14,15],1),([0,1,2,11,15,16],3),([0,1,2,3,11,15,16,17],4),
    ([0,1,2,3,7,11,15,16,17,18],5),([0,1,2,3,7,11,15,16,17,18,19],5),([0,1,2,15,19,20],3),([0,1,2,3,15,19,20,21],4),
    ([0,1,2,3,7,15,19,20,21,22],5),([0,1,2,3,7,11,15,19,20,21,22,23],6),([15,19,20,22,23,24],3),([15,19,20,21,22,23,24,25],4),
    ([15,19,20,21,22,23,24,25,26],4),([15,19,20,23,26,27],3),([15,19,20,21,23,26,27,28],4),([15,19,20,21,22,23,26,27,28,29],5),
    ([23,26,27,28,29,30],3),([23,26,27,28,29,30,31],3),([28,29,31,32],1),([23,26,27,29,32,33],3),
    ([23,26,27,28,29,32,33,34],4),([23,26,27,28,29,32,33,34,35],4),([23,26,27,32,35,36],3),([23,26,27,28,32,35,36,37],4),
    ([23,26,27,28,29,32,35,36,37,38],5),([32,35,36,37,38,39],3),([32,35,36,37,38,39,40],3),([32,35,36,38,40,41],3),
    ([32,35,36,37,38,40,41,42],4),([38,40,41,42,43],2),([41,42,43,44],1),([41,42,44,45],1),
    ([38,40,41,42,45,46],3),([38,40,41,42,45,46,47],3),([42,45,47,48],1),([38,40,41,45,48,49],3),
    ([38,40,41,42,45,48,49,50],4),([38,40,41,42,45,48,49,50,51],4),([38,40,41,48,51,52],3),([38,40,41,42,48,51,52,53],4),
    ([38,40,41,42,45,48,51,52,53,54],5),([48,51,52,53,54,55],3),([48,51,52,53,54,55,56],3),([48,51,52,54,56,57],3),
    ([48,51,52,53,54,56,57,58],4),([54,56,57,58,59],2),([57,58,59,60],1),([54,56,57,58,60,61],3),
    ([54,56,57,58,60,61,62],3),([54,56,57,60,62,63],3),([54,56,57,58,60,62,63,64],4),([60,62,63,64,65],2),
    ([60,62,63,64,65,66],3),([23,26,27,28,64,65,66,67],4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_32 : mChain 1 k4_31=some k4_32 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_33 : Pat := k4_32.dropLast++[([15,19,20,21,64,65,66,67],4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_33 : mChain 1 k4_32=some k4_33 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_34 : Pat := k4_33.dropLast++[([0,1,2,3,64,65,66,67],4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_34 : mChain 1 k4_33=some k4_34 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_35 : Pat := k4_34.dropLast++[([64,65,66,67],1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_35 : mChain 1 k4_34=some k4_35 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private theorem chain_4_35 : mChain 35 (Stages.startTape 4)=some k4_35 := (mChain_concat (mChain_concat (mChain_concat (mChain_concat (mChain_concat chain_4_30 check_4_31) check_4_32) check_4_33) check_4_34) check_4_35)

private def k4_36 : Pat := k4_35.dropLast++[([60,62,63,65,66,67],3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_36 : mChain 1 k4_35=some k4_36 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_37 : Pat := k4_36.dropLast++[([54,56,57,65,66,67],3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_37 : mChain 1 k4_36=some k4_37 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_38 : Pat := k4_37.dropLast++[([48,51,52,65,66,67],3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_38 : mChain 1 k4_37=some k4_38 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_39 : Pat := k4_38.dropLast++[([38,40,41,65,66,67],3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_39 : mChain 1 k4_38=some k4_39 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_40 : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),
    ([2,3,5,6],1),([2,3,6,7],1),([0,1,2,3,7,8],3),([0,1,2,3,7,8,9],3),
    ([3,7,9,10],1),([3,7,10,11],1),([0,1,2,7,11,12],3),([0,1,2,3,7,11,12,13],4),
    ([0,1,2,3,7,11,12,13,14],4),([7,11,14,15],1),([0,1,2,11,15,16],3),([0,1,2,3,11,15,16,17],4),
    ([0,1,2,3,7,11,15,16,17,18],5),([0,1,2,3,7,11,15,16,17,18,19],5),([0,1,2,15,19,20],3),([0,1,2,3,15,19,20,21],4),
    ([0,1,2,3,7,15,19,20,21,22],5),([0,1,2,3,7,11,15,19,20,21,22,23],6),([15,19,20,22,23,24],3),([15,19,20,21,22,23,24,25],4),
    ([15,19,20,21,22,23,24,25,26],4),([15,19,20,23,26,27],3),([15,19,20,21,23,26,27,28],4),([15,19,20,21,22,23,26,27,28,29],5),
    ([23,26,27,28,29,30],3),([23,26,27,28,29,30,31],3),([28,29,31,32],1),([23,26,27,29,32,33],3),
    ([23,26,27,28,29,32,33,34],4),([23,26,27,28,29,32,33,34,35],4),([23,26,27,32,35,36],3),([23,26,27,28,32,35,36,37],4),
    ([23,26,27,28,29,32,35,36,37,38],5),([32,35,36,37,38,39],3),([32,35,36,37,38,39,40],3),([32,35,36,38,40,41],3),
    ([32,35,36,37,38,40,41,42],4),([38,40,41,42,43],2),([41,42,43,44],1),([41,42,44,45],1),
    ([38,40,41,42,45,46],3),([38,40,41,42,45,46,47],3),([42,45,47,48],1),([38,40,41,45,48,49],3),
    ([38,40,41,42,45,48,49,50],4),([38,40,41,42,45,48,49,50,51],4),([38,40,41,48,51,52],3),([38,40,41,42,48,51,52,53],4),
    ([38,40,41,42,45,48,51,52,53,54],5),([48,51,52,53,54,55],3),([48,51,52,53,54,55,56],3),([48,51,52,54,56,57],3),
    ([48,51,52,53,54,56,57,58],4),([54,56,57,58,59],2),([57,58,59,60],1),([54,56,57,58,60,61],3),
    ([54,56,57,58,60,61,62],3),([54,56,57,60,62,63],3),([54,56,57,58,60,62,63,64],4),([60,62,63,64,65],2),
    ([60,62,63,64,65,66],3),([32,35,36,65,66,67],3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_40 : mChain 1 k4_39=some k4_40 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private theorem chain_4_40 : mChain 40 (Stages.startTape 4)=some k4_40 := (mChain_concat (mChain_concat (mChain_concat (mChain_concat (mChain_concat chain_4_35 check_4_36) check_4_37) check_4_38) check_4_39) check_4_40)

private def k4_41 : Pat := k4_40.dropLast++[([23,26,27,65,66,67],3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_41 : mChain 1 k4_40=some k4_41 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private def k4_42 : Pat := k4_41.dropLast++[([15,19,20,65,66,67],3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_42 : mChain 1 k4_41=some k4_42 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

def first4 : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),
    ([2,3,5,6],1),([2,3,6,7],1),([0,1,2,3,7,8],3),([0,1,2,3,7,8,9],3),
    ([3,7,9,10],1),([3,7,10,11],1),([0,1,2,7,11,12],3),([0,1,2,3,7,11,12,13],4),
    ([0,1,2,3,7,11,12,13,14],4),([7,11,14,15],1),([0,1,2,11,15,16],3),([0,1,2,3,11,15,16,17],4),
    ([0,1,2,3,7,11,15,16,17,18],5),([0,1,2,3,7,11,15,16,17,18,19],5),([0,1,2,15,19,20],3),([0,1,2,3,15,19,20,21],4),
    ([0,1,2,3,7,15,19,20,21,22],5),([0,1,2,3,7,11,15,19,20,21,22,23],6),([15,19,20,22,23,24],3),([15,19,20,21,22,23,24,25],4),
    ([15,19,20,21,22,23,24,25,26],4),([15,19,20,23,26,27],3),([15,19,20,21,23,26,27,28],4),([15,19,20,21,22,23,26,27,28,29],5),
    ([23,26,27,28,29,30],3),([23,26,27,28,29,30,31],3),([28,29,31,32],1),([23,26,27,29,32,33],3),
    ([23,26,27,28,29,32,33,34],4),([23,26,27,28,29,32,33,34,35],4),([23,26,27,32,35,36],3),([23,26,27,28,32,35,36,37],4),
    ([23,26,27,28,29,32,35,36,37,38],5),([32,35,36,37,38,39],3),([32,35,36,37,38,39,40],3),([32,35,36,38,40,41],3),
    ([32,35,36,37,38,40,41,42],4),([38,40,41,42,43],2),([41,42,43,44],1),([41,42,44,45],1),
    ([38,40,41,42,45,46],3),([38,40,41,42,45,46,47],3),([42,45,47,48],1),([38,40,41,45,48,49],3),
    ([38,40,41,42,45,48,49,50],4),([38,40,41,42,45,48,49,50,51],4),([38,40,41,48,51,52],3),([38,40,41,42,48,51,52,53],4),
    ([38,40,41,42,45,48,51,52,53,54],5),([48,51,52,53,54,55],3),([48,51,52,53,54,55,56],3),([48,51,52,54,56,57],3),
    ([48,51,52,53,54,56,57,58],4),([54,56,57,58,59],2),([57,58,59,60],1),([54,56,57,58,60,61],3),
    ([54,56,57,58,60,61,62],3),([54,56,57,60,62,63],3),([54,56,57,58,60,62,63,64],4),([60,62,63,64,65],2),
    ([60,62,63,64,65,66],3),([0,1,2,65,66,67],3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem check_4_43 : mChain 1 k4_42=some first4 := by
  exact ordinary (by decide) (by decide) (stable_of_local (by decide))

private theorem chain_4_43 : mChain 43 (Stages.startTape 4)=some first4 := (mChain_concat (mChain_concat (mChain_concat chain_4_40 check_4_41) check_4_42) check_4_43)

theorem first4_trace : mChain 43 (Stages.startTape 4)=some first4 := chain_4_43


#print axioms first4_trace
end LogicUnity.CrossRepo.RawFourPairFixture
