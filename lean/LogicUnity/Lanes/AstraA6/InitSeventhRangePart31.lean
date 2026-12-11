import LogicUnity.Lanes.AstraA6.InitSeventhRangePart30

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_127 : seventhRunCert 127 := by
  let T := seventhRunTerm 127
  let S := seventhRunTerm 128
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 7++List.range' 133 11)),11)
  have A : fromEnd T.1 (T.2+2)=142 := by decide +kernel
  have E : P.getD (142-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 7) = some (List.range' 5 7) := by
    exact apEntry_old_run T.1 T.2 5 7 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 133 8) = some (List.range' 581 8) := by
    exact apEntry_lookup_run T.1 T.2 133 581 8
      ([]) ((List.range' 141 3++(List.range' 581 8++List.range' 639 3))) (List.range' 133 11) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 141 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 141 639 1
      (List.range' 133 8) ((List.range' 142 2++(List.range' 581 8++List.range' 639 3))) ((List.range' 133 11++List.range' 581 8)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 142 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 142 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+142-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 7++(List.range' 133 8++(List.range' 141 1++List.range' 142 2)))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 7++(List.range' 581 8++(List.range' 639 1++List.range' 640 2)))) := by decide +kernel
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


theorem seventh_run_range_cert_128 : seventhRunCert 128 := by
  let T := seventhRunTerm 128
  let S := seventhRunTerm 129
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := (([3]++(List.range' 5 2++List.range' 9 3)),3)
  have A : fromEnd T.1 (T.2+2)=10 := by decide +kernel
  have E : P.getD (10-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 3 1) = some (List.range' 584 1) := by
    exact apEntry_lookup_run T.1 T.2 3 584 1
      (List.range' 0 3) ((List.range' 5 7++(List.range' 581 8++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 7++List.range' 581 3))) ((List.range' 585 4++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 2) = some (List.range' 585 2) := by
    exact apEntry_lookup_run T.1 T.2 5 585 2
      (List.range' 0 4) ((List.range' 7 5++(List.range' 581 8++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 7++List.range' 581 4))) ((List.range' 587 2++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 9 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 9 639 1
      ((List.range' 0 4++List.range' 5 4)) ((List.range' 10 2++(List.range' 581 8++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 7++List.range' 581 8))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 10 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 10 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+10-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 3 1++(List.range' 5 2++(List.range' 9 1++List.range' 10 2))) := by decide +kernel
  have sx : S.1=(List.range' 584 1++(List.range' 585 2++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_129 : seventhRunCert 129 := by
  let T := seventhRunTerm 129
  let S := seventhRunTerm 130
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 72++List.range' 515 72),72)
  have A : fromEnd T.1 (T.2+2)=585 := by decide +kernel
  have E : P.getD (585-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 72) = some (List.range' 389 72) := by
    exact apEntry_old_run T.1 T.2 389 72 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 69) = some (List.range' 515 69) := by
    exact apEntry_old_run T.1 T.2 515 69 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 584 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 584 639 1
      ([]) ((List.range' 585 2++List.range' 639 3)) (List.range' 584 3) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 585 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 585 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+585-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 72++(List.range' 515 69++(List.range' 584 1++List.range' 585 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 72++(List.range' 515 69++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_130 : seventhRunCert 130 := by
  let T := seventhRunTerm 130
  let S := seventhRunTerm 131
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 261 72++List.range' 389 72),72)
  have A : fromEnd T.1 (T.2+2)=459 := by decide +kernel
  have E : P.getD (459-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 72) = some (List.range' 261 72) := by
    exact apEntry_old_run T.1 T.2 261 72 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 69) = some (List.range' 515 69) := by
    exact apEntry_lookup_run T.1 T.2 389 515 69
      ([]) ((List.range' 458 3++(List.range' 515 69++List.range' 639 3))) (List.range' 389 72) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 458 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 458 639 1
      (List.range' 389 69) ((List.range' 459 2++(List.range' 515 69++List.range' 639 3))) ((List.range' 389 72++List.range' 515 69)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 459 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 459 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+459-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 72++(List.range' 389 69++(List.range' 458 1++List.range' 459 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 72++(List.range' 515 69++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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
