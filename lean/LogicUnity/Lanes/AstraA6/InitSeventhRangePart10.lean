import LogicUnity.Lanes.AstraA6.InitSeventhRangePart9

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_43 : seventhRunCert 43 := by
  let T := seventhRunTerm 43
  let S := seventhRunTerm 44
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 11++(List.range' 68 2++List.range' 71 23)))),25)
  have A : fromEnd T.1 (T.2+2)=92 := by decide +kernel
  have E : P.getD (92-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 515 4) := by
    exact apEntry_lookup_run T.1 T.2 0 515 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 23++(List.range' 515 86++List.range' 637 5))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 23)))) ((List.range' 519 82++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 519 10) := by
    exact apEntry_lookup_run T.1 T.2 5 519 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 23++(List.range' 515 86++List.range' 637 5)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 515 4))))) ((List.range' 529 72++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 11) = some (List.range' 529 11) := by
    exact apEntry_lookup_run T.1 T.2 16 529 11
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 27 43++(List.range' 71 23++(List.range' 515 86++List.range' 637 5)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 515 14))))) ((List.range' 540 61++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 581 2) := by
    exact apEntry_lookup_run T.1 T.2 68 581 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 23++(List.range' 515 86++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 515 66))))) ((List.range' 583 18++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 18) = some (List.range' 583 18) := by
    exact apEntry_lookup_run T.1 T.2 71 583 18
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 89 5++(List.range' 515 86++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 515 68))))) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 89 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 89 637 3
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 18)))) ((List.range' 92 2++(List.range' 515 86++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 515 86))))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 92 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 92 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+92-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 11++(List.range' 68 2++(List.range' 71 18++(List.range' 89 3++List.range' 92 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 515 4++(List.range' 519 10++(List.range' 529 11++(List.range' 581 2++(List.range' 583 18++(List.range' 637 3++List.range' 640 2)))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (optMap_append_some (apEntry T.1 T.2) slice5 (slice6))))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem seventh_run_range_cert_44 : seventhRunCert 44 := by
  let T := seventhRunTerm 44
  let S := seventhRunTerm 45
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 25++List.range' 515 25),25)
  have A : fromEnd T.1 (T.2+2)=538 := by decide +kernel
  have E : P.getD (538-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 25) = some (List.range' 389 25) := by
    exact apEntry_old_run T.1 T.2 389 25 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 20) = some (List.range' 581 20) := by
    exact apEntry_lookup_run T.1 T.2 515 581 20
      ([]) ((List.range' 535 5++(List.range' 581 20++List.range' 637 5))) (List.range' 515 25) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 535 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 535 637 3
      (List.range' 515 20) ((List.range' 538 2++(List.range' 581 20++List.range' 637 5))) ((List.range' 515 25++List.range' 581 20)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 538 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 538 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+538-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 25++(List.range' 515 20++(List.range' 535 3++List.range' 538 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 25++(List.range' 581 20++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem seventh_run_range_cert_45 : seventhRunCert 45 := by
  let T := seventhRunTerm 45
  let S := seventhRunTerm 46
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 261 25++List.range' 389 25),25)
  have A : fromEnd T.1 (T.2+2)=412 := by decide +kernel
  have E : P.getD (412-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 25) = some (List.range' 261 25) := by
    exact apEntry_old_run T.1 T.2 261 25 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 20) = some (List.range' 581 20) := by
    exact apEntry_lookup_run T.1 T.2 389 581 20
      ([]) ((List.range' 409 5++(List.range' 581 20++List.range' 637 5))) (List.range' 389 25) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 409 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 409 637 3
      (List.range' 389 20) ((List.range' 412 2++(List.range' 581 20++List.range' 637 5))) ((List.range' 389 25++List.range' 581 20)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 412 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 412 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+412-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 25++(List.range' 389 20++(List.range' 409 3++List.range' 412 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 25++(List.range' 581 20++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem seventh_run_range_cert_46 : seventhRunCert 46 := by
  let T := seventhRunTerm 46
  let S := seventhRunTerm 47
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 25++List.range' 261 25),25)
  have A : fromEnd T.1 (T.2+2)=284 := by decide +kernel
  have E : P.getD (284-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 25) = some (List.range' 133 25) := by
    exact apEntry_old_run T.1 T.2 133 25 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 20) = some (List.range' 581 20) := by
    exact apEntry_lookup_run T.1 T.2 261 581 20
      ([]) ((List.range' 281 5++(List.range' 581 20++List.range' 637 5))) (List.range' 261 25) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 281 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 281 637 3
      (List.range' 261 20) ((List.range' 284 2++(List.range' 581 20++List.range' 637 5))) ((List.range' 261 25++List.range' 581 20)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 284 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 284 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+284-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 25++(List.range' 261 20++(List.range' 281 3++List.range' 284 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 25++(List.range' 581 20++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel

end LogicUnity.Lanes.AstraA6
