import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart31

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_128 : thirteenthRunCert 128 := by
  let T := thirteenthRunTerm 128
  let S := thirteenthRunTerm 129
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 79++List.range' 639 79),79)
  have A : fromEnd T.1 (T.2+2)=716 := by decide +kernel
  have E : P.getD (716-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 79) = some (List.range' 515 79) := by
    exact apEntry_old_run T.1 T.2 515 79 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 74) = some (List.range' 761 74) := by
    exact apEntry_lookup_run T.1 T.2 639 761 74
      ([]) ((List.range' 713 5++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) (List.range' 639 79) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 713 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 713 877 2
      (List.range' 639 74) ((List.range' 715 3++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 79++List.range' 761 74)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 715 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 715 883 1
      (List.range' 639 76) ((List.range' 716 2++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 79++(List.range' 761 74++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 716 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 716 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+716-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 79++(List.range' 639 74++(List.range' 713 2++(List.range' 715 1++List.range' 716 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 79++(List.range' 761 74++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_129 : thirteenthRunCert 129 := by
  let T := thirteenthRunTerm 129
  let S := thirteenthRunTerm 130
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 79++List.range' 515 79),79)
  have A : fromEnd T.1 (T.2+2)=592 := by decide +kernel
  have E : P.getD (592-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 79) = some (List.range' 389 79) := by
    exact apEntry_old_run T.1 T.2 389 79 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 74) = some (List.range' 761 74) := by
    exact apEntry_lookup_run T.1 T.2 515 761 74
      ([]) ((List.range' 589 5++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) (List.range' 515 79) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 589 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 589 877 2
      (List.range' 515 74) ((List.range' 591 3++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 79++List.range' 761 74)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 591 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 591 883 1
      (List.range' 515 76) ((List.range' 592 2++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 79++(List.range' 761 74++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 592 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 592 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+592-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 79++(List.range' 515 74++(List.range' 589 2++(List.range' 591 1++List.range' 592 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 79++(List.range' 761 74++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_130 : thirteenthRunCert 130 := by
  let T := thirteenthRunTerm 130
  let S := thirteenthRunTerm 131
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 79++List.range' 389 79),79)
  have A : fromEnd T.1 (T.2+2)=466 := by decide +kernel
  have E : P.getD (466-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 79) = some (List.range' 261 79) := by
    exact apEntry_old_run T.1 T.2 261 79 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 74) = some (List.range' 761 74) := by
    exact apEntry_lookup_run T.1 T.2 389 761 74
      ([]) ((List.range' 463 5++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) (List.range' 389 79) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 463 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 463 877 2
      (List.range' 389 74) ((List.range' 465 3++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 79++List.range' 761 74)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 465 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 465 883 1
      (List.range' 389 76) ((List.range' 466 2++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 79++(List.range' 761 74++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 466 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 466 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+466-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 79++(List.range' 389 74++(List.range' 463 2++(List.range' 465 1++List.range' 466 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 79++(List.range' 761 74++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_131 : thirteenthRunCert 131 := by
  let T := thirteenthRunTerm 131
  let S := thirteenthRunTerm 132
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 79++List.range' 261 79),79)
  have A : fromEnd T.1 (T.2+2)=338 := by decide +kernel
  have E : P.getD (338-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 79) = some (List.range' 133 79) := by
    exact apEntry_old_run T.1 T.2 133 79 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 74) = some (List.range' 761 74) := by
    exact apEntry_lookup_run T.1 T.2 261 761 74
      ([]) ((List.range' 335 5++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) (List.range' 261 79) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 335 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 335 877 2
      (List.range' 261 74) ((List.range' 337 3++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 79++List.range' 761 74)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 337 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 337 883 1
      (List.range' 261 76) ((List.range' 338 2++(List.range' 761 74++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 79++(List.range' 761 74++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 338 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 338 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+338-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 79++(List.range' 261 74++(List.range' 335 2++(List.range' 337 1++List.range' 338 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 79++(List.range' 761 74++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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
