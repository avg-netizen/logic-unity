import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart34

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_140 : thirteenthRunCert 140 := by
  let T := thirteenthRunTerm 140
  let S := thirteenthRunTerm 141
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := (([3]++List.range' 5 9),5)
  have A : fromEnd T.1 (T.2+2)=12 := by decide +kernel
  have E : P.getD (12-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 3 1) = some (List.range' 830 1) := by
    exact apEntry_lookup_run T.1 T.2 3 830 1
      (List.range' 0 3) ((List.range' 5 9++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 9++List.range' 827 3))) ((List.range' 831 4++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 4) = some (List.range' 831 4) := by
    exact apEntry_lookup_run T.1 T.2 5 831 4
      (List.range' 0 4) ((List.range' 9 5++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 9++List.range' 827 4))) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 9 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 9 877 2
      ((List.range' 0 4++List.range' 5 4)) ((List.range' 11 3++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 9++List.range' 827 8))) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 11 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 11 883 1
      ((List.range' 0 4++List.range' 5 6)) ((List.range' 12 2++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 9++(List.range' 827 8++List.range' 877 2)))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 12 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 12 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+12-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 3 1++(List.range' 5 4++(List.range' 9 2++(List.range' 11 1++List.range' 12 2)))) := by decide +kernel
  have sx : S.1=(List.range' 830 1++(List.range' 831 4++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem thirteenth_run_cert_141 : thirteenthRunCert 141 := by
  let T := thirteenthRunTerm 141
  let S := thirteenthRunTerm 142
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 74++List.range' 761 74),74)
  have A : fromEnd T.1 (T.2+2)=833 := by decide +kernel
  have E : P.getD (833-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 74) = some (List.range' 639 74) := by
    exact apEntry_old_run T.1 T.2 639 74 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 69) = some (List.range' 761 69) := by
    exact apEntry_old_run T.1 T.2 761 69 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 830 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 830 877 2
      ([]) ((List.range' 832 3++(List.range' 877 2++List.range' 883 3))) (List.range' 830 5) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 832 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 832 883 1
      (List.range' 830 2) ((List.range' 833 2++(List.range' 877 2++List.range' 883 3))) ((List.range' 830 5++List.range' 877 2)) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 833 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 833 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+833-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 74++(List.range' 761 69++(List.range' 830 2++(List.range' 832 1++List.range' 833 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 74++(List.range' 761 69++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem thirteenth_run_cert_142 : thirteenthRunCert 142 := by
  let T := thirteenthRunTerm 142
  let S := thirteenthRunTerm 143
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 74++List.range' 639 74),74)
  have A : fromEnd T.1 (T.2+2)=711 := by decide +kernel
  have E : P.getD (711-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 74) = some (List.range' 515 74) := by
    exact apEntry_old_run T.1 T.2 515 74 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 69) = some (List.range' 761 69) := by
    exact apEntry_lookup_run T.1 T.2 639 761 69
      ([]) ((List.range' 708 5++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) (List.range' 639 74) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 708 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 708 877 2
      (List.range' 639 69) ((List.range' 710 3++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 74++List.range' 761 69)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 710 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 710 883 1
      (List.range' 639 71) ((List.range' 711 2++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 74++(List.range' 761 69++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 711 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 711 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+711-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 74++(List.range' 639 69++(List.range' 708 2++(List.range' 710 1++List.range' 711 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 74++(List.range' 761 69++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem thirteenth_run_cert_143 : thirteenthRunCert 143 := by
  let T := thirteenthRunTerm 143
  let S := thirteenthRunTerm 144
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 74++List.range' 515 74),74)
  have A : fromEnd T.1 (T.2+2)=587 := by decide +kernel
  have E : P.getD (587-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 74) = some (List.range' 389 74) := by
    exact apEntry_old_run T.1 T.2 389 74 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 69) = some (List.range' 761 69) := by
    exact apEntry_lookup_run T.1 T.2 515 761 69
      ([]) ((List.range' 584 5++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) (List.range' 515 74) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 584 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 584 877 2
      (List.range' 515 69) ((List.range' 586 3++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 74++List.range' 761 69)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 586 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 586 883 1
      (List.range' 515 71) ((List.range' 587 2++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 74++(List.range' 761 69++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 587 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 587 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+587-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 74++(List.range' 515 69++(List.range' 584 2++(List.range' 586 1++List.range' 587 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 74++(List.range' 761 69++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel

end LogicUnity.Lanes.AstraA6
