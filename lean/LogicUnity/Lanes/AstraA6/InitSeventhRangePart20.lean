import LogicUnity.Lanes.AstraA6.InitSeventhRangePart19

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_83 : seventhRunCert 83 := by
  let T := seventhRunTerm 83
  let S := seventhRunTerm 84
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 39++(List.range' 68 2++List.range' 71 51)))),53)
  have A : fromEnd T.1 (T.2+2)=120 := by decide +kernel
  have E : P.getD (120-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 515 4) := by
    exact apEntry_lookup_run T.1 T.2 0 515 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 51++(List.range' 515 116++List.range' 639 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 51)))) ((List.range' 519 112++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 519 10) := by
    exact apEntry_lookup_run T.1 T.2 5 519 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 51++(List.range' 515 116++List.range' 639 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 51++List.range' 515 4))))) ((List.range' 529 102++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 39) = some (List.range' 529 39) := by
    exact apEntry_lookup_run T.1 T.2 16 529 39
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 55 15++(List.range' 71 51++(List.range' 515 116++List.range' 639 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 51++List.range' 515 14))))) ((List.range' 568 63++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 581 2) := by
    exact apEntry_lookup_run T.1 T.2 68 581 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 51++(List.range' 515 116++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 51++List.range' 515 66))))) ((List.range' 583 48++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 48) = some (List.range' 583 48) := by
    exact apEntry_lookup_run T.1 T.2 71 583 48
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 119 3++(List.range' 515 116++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 51++List.range' 515 68))))) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 119 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 119 639 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 48)))) ((List.range' 120 2++(List.range' 515 116++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 51++List.range' 515 116))))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 120 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 120 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+120-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 39++(List.range' 68 2++(List.range' 71 48++(List.range' 119 1++List.range' 120 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 515 4++(List.range' 519 10++(List.range' 529 39++(List.range' 581 2++(List.range' 583 48++(List.range' 639 1++List.range' 640 2)))))) := by decide +kernel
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


theorem seventh_run_range_cert_84 : seventhRunCert 84 := by
  let T := seventhRunTerm 84
  let S := seventhRunTerm 85
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 53++List.range' 515 53),53)
  have A : fromEnd T.1 (T.2+2)=566 := by decide +kernel
  have E : P.getD (566-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 53) = some (List.range' 389 53) := by
    exact apEntry_old_run T.1 T.2 389 53 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 50) = some (List.range' 581 50) := by
    exact apEntry_lookup_run T.1 T.2 515 581 50
      ([]) ((List.range' 565 3++(List.range' 581 50++List.range' 639 3))) (List.range' 515 53) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 565 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 565 639 1
      (List.range' 515 50) ((List.range' 566 2++(List.range' 581 50++List.range' 639 3))) ((List.range' 515 53++List.range' 581 50)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 566 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 566 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+566-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 53++(List.range' 515 50++(List.range' 565 1++List.range' 566 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 53++(List.range' 581 50++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_85 : seventhRunCert 85 := by
  let T := seventhRunTerm 85
  let S := seventhRunTerm 86
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 261 53++List.range' 389 53),53)
  have A : fromEnd T.1 (T.2+2)=440 := by decide +kernel
  have E : P.getD (440-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 53) = some (List.range' 261 53) := by
    exact apEntry_old_run T.1 T.2 261 53 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 50) = some (List.range' 581 50) := by
    exact apEntry_lookup_run T.1 T.2 389 581 50
      ([]) ((List.range' 439 3++(List.range' 581 50++List.range' 639 3))) (List.range' 389 53) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 439 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 439 639 1
      (List.range' 389 50) ((List.range' 440 2++(List.range' 581 50++List.range' 639 3))) ((List.range' 389 53++List.range' 581 50)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 440 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 440 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+440-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 53++(List.range' 389 50++(List.range' 439 1++List.range' 440 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 53++(List.range' 581 50++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_86 : seventhRunCert 86 := by
  let T := seventhRunTerm 86
  let S := seventhRunTerm 87
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 53++List.range' 261 53),53)
  have A : fromEnd T.1 (T.2+2)=312 := by decide +kernel
  have E : P.getD (312-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 53) = some (List.range' 133 53) := by
    exact apEntry_old_run T.1 T.2 133 53 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 50) = some (List.range' 581 50) := by
    exact apEntry_lookup_run T.1 T.2 261 581 50
      ([]) ((List.range' 311 3++(List.range' 581 50++List.range' 639 3))) (List.range' 261 53) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 311 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 311 639 1
      (List.range' 261 50) ((List.range' 312 2++(List.range' 581 50++List.range' 639 3))) ((List.range' 261 53++List.range' 581 50)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 312 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 312 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+312-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 53++(List.range' 261 50++(List.range' 311 1++List.range' 312 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 53++(List.range' 581 50++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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
