import LogicUnity.Lanes.AstraA6.InitSeventhRangePart12

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_55 : seventhRunCert 55 := by
  let T := seventhRunTerm 55
  let S := seventhRunTerm 56
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 261 13++List.range' 389 13),13)
  have A : fromEnd T.1 (T.2+2)=400 := by decide +kernel
  have E : P.getD (400-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 13) = some (List.range' 261 13) := by
    exact apEntry_old_run T.1 T.2 261 13 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 8) = some (List.range' 581 8) := by
    exact apEntry_lookup_run T.1 T.2 389 581 8
      ([]) ((List.range' 397 5++(List.range' 581 8++List.range' 637 5))) (List.range' 389 13) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 397 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 397 637 3
      (List.range' 389 8) ((List.range' 400 2++(List.range' 581 8++List.range' 637 5))) ((List.range' 389 13++List.range' 581 8)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 400 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 400 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+400-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 13++(List.range' 389 8++(List.range' 397 3++List.range' 400 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 13++(List.range' 581 8++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_56 : seventhRunCert 56 := by
  let T := seventhRunTerm 56
  let S := seventhRunTerm 57
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 13++List.range' 261 13),13)
  have A : fromEnd T.1 (T.2+2)=272 := by decide +kernel
  have E : P.getD (272-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 13) = some (List.range' 133 13) := by
    exact apEntry_old_run T.1 T.2 133 13 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 8) = some (List.range' 581 8) := by
    exact apEntry_lookup_run T.1 T.2 261 581 8
      ([]) ((List.range' 269 5++(List.range' 581 8++List.range' 637 5))) (List.range' 261 13) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 269 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 269 637 3
      (List.range' 261 8) ((List.range' 272 2++(List.range' 581 8++List.range' 637 5))) ((List.range' 261 13++List.range' 581 8)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 272 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 272 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+272-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 13++(List.range' 261 8++(List.range' 269 3++List.range' 272 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 13++(List.range' 581 8++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_57 : seventhRunCert 57 := by
  let T := seventhRunTerm 57
  let S := seventhRunTerm 58
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 9++List.range' 133 13)),13)
  have A : fromEnd T.1 (T.2+2)=144 := by decide +kernel
  have E : P.getD (144-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 9) = some (List.range' 5 9) := by
    exact apEntry_old_run T.1 T.2 5 9 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 133 8) = some (List.range' 581 8) := by
    exact apEntry_lookup_run T.1 T.2 133 581 8
      ([]) ((List.range' 141 5++(List.range' 581 8++List.range' 637 5))) (List.range' 133 13) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 141 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 141 637 3
      (List.range' 133 8) ((List.range' 144 2++(List.range' 581 8++List.range' 637 5))) ((List.range' 133 13++List.range' 581 8)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 144 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 144 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+144-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 9++(List.range' 133 8++(List.range' 141 3++List.range' 144 2)))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 9++(List.range' 581 8++(List.range' 637 3++List.range' 640 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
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


theorem seventh_run_range_cert_58 : seventhRunCert 58 := by
  let T := seventhRunTerm 58
  let S := seventhRunTerm 59
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := (([3]++List.range' 5 9),5)
  have A : fromEnd T.1 (T.2+2)=12 := by decide +kernel
  have E : P.getD (12-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 3 1) = some (List.range' 584 1) := by
    exact apEntry_lookup_run T.1 T.2 3 584 1
      (List.range' 0 3) ((List.range' 5 9++(List.range' 581 8++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 9++List.range' 581 3))) ((List.range' 585 4++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 4) = some (List.range' 585 4) := by
    exact apEntry_lookup_run T.1 T.2 5 585 4
      (List.range' 0 4) ((List.range' 9 5++(List.range' 581 8++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 9++List.range' 581 4))) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 9 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 9 637 3
      ((List.range' 0 4++List.range' 5 4)) ((List.range' 12 2++(List.range' 581 8++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 9++List.range' 581 8))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 12 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 12 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+12-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 3 1++(List.range' 5 4++(List.range' 9 3++List.range' 12 2))) := by decide +kernel
  have sx : S.1=(List.range' 584 1++(List.range' 585 4++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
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
