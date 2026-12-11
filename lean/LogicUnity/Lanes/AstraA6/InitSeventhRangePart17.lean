import LogicUnity.Lanes.AstraA6.InitSeventhRangePart16

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_71 : seventhRunCert 71 := by
  let T := seventhRunTerm 71
  let S := seventhRunTerm 72
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 125++List.range' 261 125),125)
  have A : fromEnd T.1 (T.2+2)=384 := by decide +kernel
  have E : P.getD (384-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 125) = some (List.range' 133 125) := by
    exact apEntry_old_run T.1 T.2 133 125 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 122) = some (List.range' 515 122) := by
    exact apEntry_lookup_run T.1 T.2 261 515 122
      ([]) ((List.range' 383 3++(List.range' 515 122++List.range' 639 3))) (List.range' 261 125) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 383 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 383 639 1
      (List.range' 261 122) ((List.range' 384 2++(List.range' 515 122++List.range' 639 3))) ((List.range' 261 125++List.range' 515 122)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 384 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 384 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+384-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 125++(List.range' 261 122++(List.range' 383 1++List.range' 384 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 125++(List.range' 515 122++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_72 : seventhRunCert 72 := by
  let T := seventhRunTerm 72
  let S := seventhRunTerm 73
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 133 125)))),125)
  have A : fromEnd T.1 (T.2+2)=256 := by decide +kernel
  have E : P.getD (256-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 57) = some (List.range' 71 57) := by
    exact apEntry_old_run T.1 T.2 71 57 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 122) = some (List.range' 515 122) := by
    exact apEntry_lookup_run T.1 T.2 133 515 122
      ([]) ((List.range' 255 3++(List.range' 515 122++List.range' 639 3))) (List.range' 133 125) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 255 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 255 639 1
      (List.range' 133 122) ((List.range' 256 2++(List.range' 515 122++List.range' 639 3))) ((List.range' 133 125++List.range' 515 122)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 256 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 256 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+256-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++(List.range' 133 122++(List.range' 255 1++List.range' 256 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++(List.range' 515 122++(List.range' 639 1++List.range' 640 2)))))) := by decide +kernel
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


theorem seventh_run_range_cert_73 : seventhRunCert 73 := by
  let T := seventhRunTerm 73
  let S := seventhRunTerm 74
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 45++(List.range' 68 2++List.range' 71 57)))),59)
  have A : fromEnd T.1 (T.2+2)=126 := by decide +kernel
  have E : P.getD (126-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 515 4) := by
    exact apEntry_lookup_run T.1 T.2 0 515 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 57++(List.range' 515 122++List.range' 639 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 57)))) ((List.range' 519 118++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 519 10) := by
    exact apEntry_lookup_run T.1 T.2 5 519 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 57++(List.range' 515 122++List.range' 639 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 515 4))))) ((List.range' 529 108++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 45) = some (List.range' 529 45) := by
    exact apEntry_lookup_run T.1 T.2 16 529 45
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 61 9++(List.range' 71 57++(List.range' 515 122++List.range' 639 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 515 14))))) ((List.range' 574 63++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 581 2) := by
    exact apEntry_lookup_run T.1 T.2 68 581 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 57++(List.range' 515 122++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 515 66))))) ((List.range' 583 54++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 54) = some (List.range' 583 54) := by
    exact apEntry_lookup_run T.1 T.2 71 583 54
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 125 3++(List.range' 515 122++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 515 68))))) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 125 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 125 639 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 54)))) ((List.range' 126 2++(List.range' 515 122++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 515 122))))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 126 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 126 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+126-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 45++(List.range' 68 2++(List.range' 71 54++(List.range' 125 1++List.range' 126 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 515 4++(List.range' 519 10++(List.range' 529 45++(List.range' 581 2++(List.range' 583 54++(List.range' 639 1++List.range' 640 2)))))) := by decide +kernel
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


theorem seventh_run_range_cert_74 : seventhRunCert 74 := by
  let T := seventhRunTerm 74
  let S := seventhRunTerm 75
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 59++List.range' 515 59),59)
  have A : fromEnd T.1 (T.2+2)=572 := by decide +kernel
  have E : P.getD (572-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 59) = some (List.range' 389 59) := by
    exact apEntry_old_run T.1 T.2 389 59 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 56) = some (List.range' 581 56) := by
    exact apEntry_lookup_run T.1 T.2 515 581 56
      ([]) ((List.range' 571 3++(List.range' 581 56++List.range' 639 3))) (List.range' 515 59) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 571 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 571 639 1
      (List.range' 515 56) ((List.range' 572 2++(List.range' 581 56++List.range' 639 3))) ((List.range' 515 59++List.range' 581 56)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 572 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 572 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+572-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 59++(List.range' 515 56++(List.range' 571 1++List.range' 572 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 59++(List.range' 581 56++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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
