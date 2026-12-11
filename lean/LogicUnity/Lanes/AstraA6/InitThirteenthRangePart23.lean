import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart22

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_92 : thirteenthRunCert 92 := by
  let T := thirteenthRunTerm 92
  let S := thirteenthRunTerm 93
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 47++List.range' 761 47),47)
  have A : fromEnd T.1 (T.2+2)=806 := by decide +kernel
  have E : P.getD (806-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 47) = some (List.range' 639 47) := by
    exact apEntry_old_run T.1 T.2 639 47 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 761 827 42
      ([]) ((List.range' 803 5++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) (List.range' 761 47) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 803 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 803 877 2
      (List.range' 761 42) ((List.range' 805 3++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 761 47++List.range' 827 42)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 805 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 805 883 1
      (List.range' 761 44) ((List.range' 806 2++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 761 47++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 806 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 806 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+806-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 47++(List.range' 761 42++(List.range' 803 2++(List.range' 805 1++List.range' 806 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 47++(List.range' 827 42++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_93 : thirteenthRunCert 93 := by
  let T := thirteenthRunTerm 93
  let S := thirteenthRunTerm 94
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 47++List.range' 639 47),47)
  have A : fromEnd T.1 (T.2+2)=684 := by decide +kernel
  have E : P.getD (684-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 47) = some (List.range' 515 47) := by
    exact apEntry_old_run T.1 T.2 515 47 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 639 827 42
      ([]) ((List.range' 681 5++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) (List.range' 639 47) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 681 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 681 877 2
      (List.range' 639 42) ((List.range' 683 3++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 47++List.range' 827 42)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 683 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 683 883 1
      (List.range' 639 44) ((List.range' 684 2++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 47++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 684 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 684 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+684-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 47++(List.range' 639 42++(List.range' 681 2++(List.range' 683 1++List.range' 684 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 47++(List.range' 827 42++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_94 : thirteenthRunCert 94 := by
  let T := thirteenthRunTerm 94
  let S := thirteenthRunTerm 95
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 47++List.range' 515 47),47)
  have A : fromEnd T.1 (T.2+2)=560 := by decide +kernel
  have E : P.getD (560-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 47) = some (List.range' 389 47) := by
    exact apEntry_old_run T.1 T.2 389 47 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 515 827 42
      ([]) ((List.range' 557 5++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) (List.range' 515 47) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 557 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 557 877 2
      (List.range' 515 42) ((List.range' 559 3++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 47++List.range' 827 42)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 559 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 559 883 1
      (List.range' 515 44) ((List.range' 560 2++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 47++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 560 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 560 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+560-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 47++(List.range' 515 42++(List.range' 557 2++(List.range' 559 1++List.range' 560 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 47++(List.range' 827 42++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_95 : thirteenthRunCert 95 := by
  let T := thirteenthRunTerm 95
  let S := thirteenthRunTerm 96
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 47++List.range' 389 47),47)
  have A : fromEnd T.1 (T.2+2)=434 := by decide +kernel
  have E : P.getD (434-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 47) = some (List.range' 261 47) := by
    exact apEntry_old_run T.1 T.2 261 47 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 389 827 42
      ([]) ((List.range' 431 5++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) (List.range' 389 47) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 431 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 431 877 2
      (List.range' 389 42) ((List.range' 433 3++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 47++List.range' 827 42)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 433 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 433 883 1
      (List.range' 389 44) ((List.range' 434 2++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 47++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 434 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 434 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+434-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 47++(List.range' 389 42++(List.range' 431 2++(List.range' 433 1++List.range' 434 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 47++(List.range' 827 42++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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
