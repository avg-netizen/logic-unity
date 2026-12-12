import LogicUnity.Lanes.AstraA6.InitSeventhRangePart4

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_23 : seventhRunCert 23 := by
  let T := seventhRunTerm 23
  let S := seventhRunTerm 24
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 33++(List.range' 68 2++List.range' 71 45)))),47)
  have A : fromEnd T.1 (T.2+2)=114 := by decide +kernel
  have E : P.getD (114-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 515 4) := by
    exact apEntry_lookup_run T.1 T.2 0 515 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 45++(List.range' 515 108++List.range' 637 5))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 45)))) ((List.range' 519 104++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 519 10) := by
    exact apEntry_lookup_run T.1 T.2 5 519 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 45++(List.range' 515 108++List.range' 637 5)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 515 4))))) ((List.range' 529 94++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 33) = some (List.range' 529 33) := by
    exact apEntry_lookup_run T.1 T.2 16 529 33
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 49 21++(List.range' 71 45++(List.range' 515 108++List.range' 637 5)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 515 14))))) ((List.range' 562 61++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 581 2) := by
    exact apEntry_lookup_run T.1 T.2 68 581 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 45++(List.range' 515 108++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 515 66))))) ((List.range' 583 40++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 40) = some (List.range' 583 40) := by
    exact apEntry_lookup_run T.1 T.2 71 583 40
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 111 5++(List.range' 515 108++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 515 68))))) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 111 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 111 637 3
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 40)))) ((List.range' 114 2++(List.range' 515 108++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 515 108))))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 114 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 114 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+114-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 33++(List.range' 68 2++(List.range' 71 40++(List.range' 111 3++List.range' 114 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 515 4++(List.range' 519 10++(List.range' 529 33++(List.range' 581 2++(List.range' 583 40++(List.range' 637 3++List.range' 640 2)))))) := by decide +kernel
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


theorem seventh_run_range_cert_24 : seventhRunCert 24 := by
  let T := seventhRunTerm 24
  let S := seventhRunTerm 25
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 47++List.range' 515 47),47)
  have A : fromEnd T.1 (T.2+2)=560 := by decide +kernel
  have E : P.getD (560-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 47) = some (List.range' 389 47) := by
    exact apEntry_old_run T.1 T.2 389 47 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 42) = some (List.range' 581 42) := by
    exact apEntry_lookup_run T.1 T.2 515 581 42
      ([]) ((List.range' 557 5++(List.range' 581 42++List.range' 637 5))) (List.range' 515 47) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 557 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 557 637 3
      (List.range' 515 42) ((List.range' 560 2++(List.range' 581 42++List.range' 637 5))) ((List.range' 515 47++List.range' 581 42)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 560 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 560 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+560-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 47++(List.range' 515 42++(List.range' 557 3++List.range' 560 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 47++(List.range' 581 42++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_25 : seventhRunCert 25 := by
  let T := seventhRunTerm 25
  let S := seventhRunTerm 26
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 261 47++List.range' 389 47),47)
  have A : fromEnd T.1 (T.2+2)=434 := by decide +kernel
  have E : P.getD (434-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 47) = some (List.range' 261 47) := by
    exact apEntry_old_run T.1 T.2 261 47 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 42) = some (List.range' 581 42) := by
    exact apEntry_lookup_run T.1 T.2 389 581 42
      ([]) ((List.range' 431 5++(List.range' 581 42++List.range' 637 5))) (List.range' 389 47) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 431 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 431 637 3
      (List.range' 389 42) ((List.range' 434 2++(List.range' 581 42++List.range' 637 5))) ((List.range' 389 47++List.range' 581 42)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 434 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 434 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+434-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 47++(List.range' 389 42++(List.range' 431 3++List.range' 434 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 47++(List.range' 581 42++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_26 : seventhRunCert 26 := by
  let T := seventhRunTerm 26
  let S := seventhRunTerm 27
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 47++List.range' 261 47),47)
  have A : fromEnd T.1 (T.2+2)=306 := by decide +kernel
  have E : P.getD (306-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 47) = some (List.range' 133 47) := by
    exact apEntry_old_run T.1 T.2 133 47 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 42) = some (List.range' 581 42) := by
    exact apEntry_lookup_run T.1 T.2 261 581 42
      ([]) ((List.range' 303 5++(List.range' 581 42++List.range' 637 5))) (List.range' 261 47) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 303 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 303 637 3
      (List.range' 261 42) ((List.range' 306 2++(List.range' 581 42++List.range' 637 5))) ((List.range' 261 47++List.range' 581 42)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 306 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 306 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+306-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 47++(List.range' 261 42++(List.range' 303 3++List.range' 306 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 47++(List.range' 581 42++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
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
