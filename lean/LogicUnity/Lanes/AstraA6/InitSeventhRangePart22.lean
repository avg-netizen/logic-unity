import LogicUnity.Lanes.AstraA6.InitSeventhRangePart21

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_91 : seventhRunCert 91 := by
  let T := seventhRunTerm 91
  let S := seventhRunTerm 92
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 111++List.range' 261 111),111)
  have A : fromEnd T.1 (T.2+2)=370 := by decide +kernel
  have E : P.getD (370-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 111) = some (List.range' 133 111) := by
    exact apEntry_old_run T.1 T.2 133 111 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 108) = some (List.range' 515 108) := by
    exact apEntry_lookup_run T.1 T.2 261 515 108
      ([]) ((List.range' 369 3++(List.range' 515 108++List.range' 639 3))) (List.range' 261 111) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 369 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 369 639 1
      (List.range' 261 108) ((List.range' 370 2++(List.range' 515 108++List.range' 639 3))) ((List.range' 261 111++List.range' 515 108)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 370 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 370 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+370-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 111++(List.range' 261 108++(List.range' 369 1++List.range' 370 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 111++(List.range' 515 108++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_92 : seventhRunCert 92 := by
  let T := seventhRunTerm 92
  let S := seventhRunTerm 93
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 43++List.range' 133 111)))),111)
  have A : fromEnd T.1 (T.2+2)=242 := by decide +kernel
  have E : P.getD (242-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 43) = some (List.range' 71 43) := by
    exact apEntry_old_run T.1 T.2 71 43 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 108) = some (List.range' 515 108) := by
    exact apEntry_lookup_run T.1 T.2 133 515 108
      ([]) ((List.range' 241 3++(List.range' 515 108++List.range' 639 3))) (List.range' 133 111) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 241 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 241 639 1
      (List.range' 133 108) ((List.range' 242 2++(List.range' 515 108++List.range' 639 3))) ((List.range' 133 111++List.range' 515 108)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 242 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 242 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+242-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 43++(List.range' 133 108++(List.range' 241 1++List.range' 242 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 43++(List.range' 515 108++(List.range' 639 1++List.range' 640 2)))))) := by decide +kernel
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


theorem seventh_run_range_cert_93 : seventhRunCert 93 := by
  let T := seventhRunTerm 93
  let S := seventhRunTerm 94
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 31++(List.range' 68 2++List.range' 71 43)))),45)
  have A : fromEnd T.1 (T.2+2)=112 := by decide +kernel
  have E : P.getD (112-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 515 4) := by
    exact apEntry_lookup_run T.1 T.2 0 515 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 43++(List.range' 515 108++List.range' 639 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 43)))) ((List.range' 519 104++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 519 10) := by
    exact apEntry_lookup_run T.1 T.2 5 519 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 43++(List.range' 515 108++List.range' 639 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 43++List.range' 515 4))))) ((List.range' 529 94++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 31) = some (List.range' 529 31) := by
    exact apEntry_lookup_run T.1 T.2 16 529 31
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 47 23++(List.range' 71 43++(List.range' 515 108++List.range' 639 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 43++List.range' 515 14))))) ((List.range' 560 63++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 581 2) := by
    exact apEntry_lookup_run T.1 T.2 68 581 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 43++(List.range' 515 108++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 43++List.range' 515 66))))) ((List.range' 583 40++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 40) = some (List.range' 583 40) := by
    exact apEntry_lookup_run T.1 T.2 71 583 40
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 111 3++(List.range' 515 108++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 43++List.range' 515 68))))) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 111 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 111 639 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 40)))) ((List.range' 112 2++(List.range' 515 108++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 43++List.range' 515 108))))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 112 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 112 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+112-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 31++(List.range' 68 2++(List.range' 71 40++(List.range' 111 1++List.range' 112 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 515 4++(List.range' 519 10++(List.range' 529 31++(List.range' 581 2++(List.range' 583 40++(List.range' 639 1++List.range' 640 2)))))) := by decide +kernel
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


theorem seventh_run_range_cert_94 : seventhRunCert 94 := by
  let T := seventhRunTerm 94
  let S := seventhRunTerm 95
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 45++List.range' 515 45),45)
  have A : fromEnd T.1 (T.2+2)=558 := by decide +kernel
  have E : P.getD (558-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 45) = some (List.range' 389 45) := by
    exact apEntry_old_run T.1 T.2 389 45 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 42) = some (List.range' 581 42) := by
    exact apEntry_lookup_run T.1 T.2 515 581 42
      ([]) ((List.range' 557 3++(List.range' 581 42++List.range' 639 3))) (List.range' 515 45) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 557 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 557 639 1
      (List.range' 515 42) ((List.range' 558 2++(List.range' 581 42++List.range' 639 3))) ((List.range' 515 45++List.range' 581 42)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 558 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 558 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+558-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 45++(List.range' 515 42++(List.range' 557 1++List.range' 558 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 45++(List.range' 581 42++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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
