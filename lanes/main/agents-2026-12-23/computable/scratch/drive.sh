#!/bin/bash
# drive.sh: builds Auto3.lean from the harness and the blocks
cd "$(dirname "$0")"; P=LogicUnity.CrossRepo.RoadCrossRoot; G=$P.Calc.Gen
(cat auto.lean; echo "open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.TrackA.Raw LogicUnity.CrossRepo
#one List.findIdx.go List.takeWhile List.dropWhile
#auto $G.tabS $G.highS $G.Wd.dS $G.stp $G.innRows $P.Calc.Src.im4 $G.opRows $G.nestS $G.capStep $G.innStep $G.ptrStep $P.Calc.two $G.rowsTo $G.Wd.wide LogicUnity.CrossRepo.BOPath.Above.Product.placed
#eval Auto.say \"BLOCK b4\""
cat b4.lean
echo "#auto $G.leafG $G.asExpr $P.Calc.Src.lv4 $P.Calc.Src.term $G.Desc.add $G.finS $G.absorbS $G.smallG $G.rpN $G.towN $G.Wd.wide $G.Wd.dS $G.Wd.shut $G.Wd.has $G.cmpG $G.sameS $G.pureD
#eval Auto.say \"BLOCK b7\""; cat b7.lean
echo "#auto $G.treeC $G.clauseK $G.cutNm $P.Walk.nameOfCut $P.Walk.lessB $P.Compose.lst $P.Compose.trm"
for b in b5 b6; do echo "#eval Auto.say \"BLOCK $b\""; cat $b.lean; done
echo "#auto $G.nameCl") > Auto3.lean
