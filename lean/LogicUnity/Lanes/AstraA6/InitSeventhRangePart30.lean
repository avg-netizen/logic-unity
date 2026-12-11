import LogicUnity.Lanes.AstraA6.InitSeventhRangePart29

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_123 : seventhRunCert 123 := by
  let T := seventhRunTerm 123
  let S := seventhRunTerm 124
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 7++(List.range' 68 2++List.range' 71 9))),11)
  have A : fromEnd T.1 (T.2+2)=78 := by decide +kernel
  have E : P.getD (78-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 515 4) := by
    exact apEntry_lookup_run T.1 T.2 0 515 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 9++(List.range' 515 74++List.range' 639 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 9)))) ((List.range' 519 70++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 7) = some (List.range' 519 7) := by
    exact apEntry_lookup_run T.1 T.2 5 519 7
      (List.range' 0 4) ((List.range' 12 3++(List.range' 16 54++(List.range' 71 9++(List.range' 515 74++List.range' 639 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 9++List.range' 515 4))))) ((List.range' 526 63++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 581 2) := by
    exact apEntry_lookup_run T.1 T.2 68 581 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 9++(List.range' 515 74++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 9++List.range' 515 66))))) ((List.range' 583 6++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 6) = some (List.range' 583 6) := by
    exact apEntry_lookup_run T.1 T.2 71 583 6
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 77 3++(List.range' 515 74++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 9++List.range' 515 68))))) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 77 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 77 639 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 6)))) ((List.range' 78 2++(List.range' 515 74++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 9++List.range' 515 74))))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 78 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 78 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+78-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 7++(List.range' 68 2++(List.range' 71 6++(List.range' 77 1++List.range' 78 2))))) := by decide +kernel
  have sx : S.1=(List.range' 515 4++(List.range' 519 7++(List.range' 581 2++(List.range' 583 6++(List.range' 639 1++List.range' 640 2))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (slice5)))))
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


theorem seventh_run_range_cert_124 : seventhRunCert 124 := by
  let T := seventhRunTerm 124
  let S := seventhRunTerm 125
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 11++List.range' 515 11),11)
  have A : fromEnd T.1 (T.2+2)=524 := by decide +kernel
  have E : P.getD (524-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 11) = some (List.range' 389 11) := by
    exact apEntry_old_run T.1 T.2 389 11 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 8) = some (List.range' 581 8) := by
    exact apEntry_lookup_run T.1 T.2 515 581 8
      ([]) ((List.range' 523 3++(List.range' 581 8++List.range' 639 3))) (List.range' 515 11) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 523 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 523 639 1
      (List.range' 515 8) ((List.range' 524 2++(List.range' 581 8++List.range' 639 3))) ((List.range' 515 11++List.range' 581 8)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 524 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 524 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+524-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 11++(List.range' 515 8++(List.range' 523 1++List.range' 524 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 11++(List.range' 581 8++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_125 : seventhRunCert 125 := by
  let T := seventhRunTerm 125
  let S := seventhRunTerm 126
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 261 11++List.range' 389 11),11)
  have A : fromEnd T.1 (T.2+2)=398 := by decide +kernel
  have E : P.getD (398-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 11) = some (List.range' 261 11) := by
    exact apEntry_old_run T.1 T.2 261 11 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 8) = some (List.range' 581 8) := by
    exact apEntry_lookup_run T.1 T.2 389 581 8
      ([]) ((List.range' 397 3++(List.range' 581 8++List.range' 639 3))) (List.range' 389 11) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 397 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 397 639 1
      (List.range' 389 8) ((List.range' 398 2++(List.range' 581 8++List.range' 639 3))) ((List.range' 389 11++List.range' 581 8)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 398 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 398 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+398-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 11++(List.range' 389 8++(List.range' 397 1++List.range' 398 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 11++(List.range' 581 8++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_126 : seventhRunCert 126 := by
  let T := seventhRunTerm 126
  let S := seventhRunTerm 127
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 11++List.range' 261 11),11)
  have A : fromEnd T.1 (T.2+2)=270 := by decide +kernel
  have E : P.getD (270-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 11) = some (List.range' 133 11) := by
    exact apEntry_old_run T.1 T.2 133 11 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 8) = some (List.range' 581 8) := by
    exact apEntry_lookup_run T.1 T.2 261 581 8
      ([]) ((List.range' 269 3++(List.range' 581 8++List.range' 639 3))) (List.range' 261 11) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 269 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 269 639 1
      (List.range' 261 8) ((List.range' 270 2++(List.range' 581 8++List.range' 639 3))) ((List.range' 261 11++List.range' 581 8)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 270 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 270 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+270-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 11++(List.range' 261 8++(List.range' 269 1++List.range' 270 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 11++(List.range' 581 8++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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
