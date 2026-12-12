import LogicUnity.Lanes.AstraA6.InitSeventhRangePart31

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_131 : seventhRunCert 131 := by
  let T := seventhRunTerm 131
  let S := seventhRunTerm 132
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 72++List.range' 261 72),72)
  have A : fromEnd T.1 (T.2+2)=331 := by decide +kernel
  have E : P.getD (331-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 72) = some (List.range' 133 72) := by
    exact apEntry_old_run T.1 T.2 133 72 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 69) = some (List.range' 515 69) := by
    exact apEntry_lookup_run T.1 T.2 261 515 69
      ([]) ((List.range' 330 3++(List.range' 515 69++List.range' 639 3))) (List.range' 261 72) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 330 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 330 639 1
      (List.range' 261 69) ((List.range' 331 2++(List.range' 515 69++List.range' 639 3))) ((List.range' 261 72++List.range' 515 69)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 331 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 331 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+331-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 72++(List.range' 261 69++(List.range' 330 1++List.range' 331 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 72++(List.range' 515 69++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_132 : seventhRunCert 132 := by
  let T := seventhRunTerm 132
  let S := seventhRunTerm 133
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++List.range' 133 72)))),72)
  have A : fromEnd T.1 (T.2+2)=203 := by decide +kernel
  have E : P.getD (203-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 4) = some (List.range' 71 4) := by
    exact apEntry_old_run T.1 T.2 71 4 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 69) = some (List.range' 515 69) := by
    exact apEntry_lookup_run T.1 T.2 133 515 69
      ([]) ((List.range' 202 3++(List.range' 515 69++List.range' 639 3))) (List.range' 133 72) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 202 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 202 639 1
      (List.range' 133 69) ((List.range' 203 2++(List.range' 515 69++List.range' 639 3))) ((List.range' 133 72++List.range' 515 69)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 203 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 203 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+203-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++(List.range' 133 69++(List.range' 202 1++List.range' 203 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++(List.range' 515 69++(List.range' 639 1++List.range' 640 2)))))) := by decide +kernel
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


theorem seventh_run_range_cert_133 : seventhRunCert 133 := by
  let T := seventhRunTerm 133
  let S := seventhRunTerm 134
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 2++(List.range' 68 2++List.range' 71 4))),6)
  have A : fromEnd T.1 (T.2+2)=73 := by decide +kernel
  have E : P.getD (73-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 515 4) := by
    exact apEntry_lookup_run T.1 T.2 0 515 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 4++(List.range' 515 69++List.range' 639 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 4)))) ((List.range' 519 65++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 2) = some (List.range' 519 2) := by
    exact apEntry_lookup_run T.1 T.2 5 519 2
      (List.range' 0 4) ((List.range' 7 8++(List.range' 16 54++(List.range' 71 4++(List.range' 515 69++List.range' 639 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++List.range' 515 4))))) ((List.range' 521 63++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 581 2) := by
    exact apEntry_lookup_run T.1 T.2 68 581 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 4++(List.range' 515 69++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++List.range' 515 66))))) (([583]++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 1) = some (List.range' 583 1) := by
    exact apEntry_lookup_run T.1 T.2 71 583 1
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 72 3++(List.range' 515 69++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++List.range' 515 68))))) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 72 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 72 639 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++[71])))) ((List.range' 73 2++(List.range' 515 69++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++List.range' 515 69))))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 73 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 73 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+73-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 2++(List.range' 68 2++(List.range' 71 1++(List.range' 72 1++List.range' 73 2))))) := by decide +kernel
  have sx : S.1=(List.range' 515 4++(List.range' 519 2++(List.range' 581 2++(List.range' 583 1++(List.range' 639 1++List.range' 640 2))))) := by decide +kernel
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


theorem seventh_run_range_cert_134 : seventhRunCert 134 := by
  let T := seventhRunTerm 134
  let S := seventhRunTerm 135
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 6++List.range' 515 6),6)
  have A : fromEnd T.1 (T.2+2)=519 := by decide +kernel
  have E : P.getD (519-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 6) = some (List.range' 389 6) := by
    exact apEntry_old_run T.1 T.2 389 6 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 3) = some (List.range' 581 3) := by
    exact apEntry_lookup_run T.1 T.2 515 581 3
      ([]) ((List.range' 518 3++(List.range' 581 3++List.range' 639 3))) (List.range' 515 6) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 518 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 518 639 1
      (List.range' 515 3) ((List.range' 519 2++(List.range' 581 3++List.range' 639 3))) ((List.range' 515 6++List.range' 581 3)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 519 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 519 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+519-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 6++(List.range' 515 3++(List.range' 518 1++List.range' 519 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 6++(List.range' 581 3++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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
