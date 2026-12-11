import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart24

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_100 : thirteenthRunCert 100 := by
  let T := thirteenthRunTerm 100
  let S := thirteenthRunTerm 101
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 103++List.range' 639 103),103)
  have A : fromEnd T.1 (T.2+2)=740 := by decide +kernel
  have E : P.getD (740-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 103) = some (List.range' 515 103) := by
    exact apEntry_old_run T.1 T.2 515 103 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 639 761 98
      ([]) ((List.range' 737 5++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) (List.range' 639 103) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 737 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 737 877 2
      (List.range' 639 98) ((List.range' 739 3++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 103++List.range' 761 98)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 739 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 739 883 1
      (List.range' 639 100) ((List.range' 740 2++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 103++(List.range' 761 98++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 740 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 740 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+740-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 103++(List.range' 639 98++(List.range' 737 2++(List.range' 739 1++List.range' 740 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 103++(List.range' 761 98++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_101 : thirteenthRunCert 101 := by
  let T := thirteenthRunTerm 101
  let S := thirteenthRunTerm 102
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 103++List.range' 515 103),103)
  have A : fromEnd T.1 (T.2+2)=616 := by decide +kernel
  have E : P.getD (616-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 103) = some (List.range' 389 103) := by
    exact apEntry_old_run T.1 T.2 389 103 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 515 761 98
      ([]) ((List.range' 613 5++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) (List.range' 515 103) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 613 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 613 877 2
      (List.range' 515 98) ((List.range' 615 3++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 103++List.range' 761 98)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 615 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 615 883 1
      (List.range' 515 100) ((List.range' 616 2++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 103++(List.range' 761 98++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 616 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 616 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+616-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 103++(List.range' 515 98++(List.range' 613 2++(List.range' 615 1++List.range' 616 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 103++(List.range' 761 98++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_102 : thirteenthRunCert 102 := by
  let T := thirteenthRunTerm 102
  let S := thirteenthRunTerm 103
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 103++List.range' 389 103),103)
  have A : fromEnd T.1 (T.2+2)=490 := by decide +kernel
  have E : P.getD (490-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 103) = some (List.range' 261 103) := by
    exact apEntry_old_run T.1 T.2 261 103 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 389 761 98
      ([]) ((List.range' 487 5++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) (List.range' 389 103) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 487 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 487 877 2
      (List.range' 389 98) ((List.range' 489 3++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 103++List.range' 761 98)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 489 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 489 883 1
      (List.range' 389 100) ((List.range' 490 2++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 103++(List.range' 761 98++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 490 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 490 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+490-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 103++(List.range' 389 98++(List.range' 487 2++(List.range' 489 1++List.range' 490 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 103++(List.range' 761 98++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_103 : thirteenthRunCert 103 := by
  let T := thirteenthRunTerm 103
  let S := thirteenthRunTerm 104
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 103++List.range' 261 103),103)
  have A : fromEnd T.1 (T.2+2)=362 := by decide +kernel
  have E : P.getD (362-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 103) = some (List.range' 133 103) := by
    exact apEntry_old_run T.1 T.2 133 103 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 261 761 98
      ([]) ((List.range' 359 5++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) (List.range' 261 103) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 359 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 359 877 2
      (List.range' 261 98) ((List.range' 361 3++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 103++List.range' 761 98)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 361 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 361 883 1
      (List.range' 261 100) ((List.range' 362 2++(List.range' 761 98++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 103++(List.range' 761 98++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 362 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 362 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+362-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 103++(List.range' 261 98++(List.range' 359 2++(List.range' 361 1++List.range' 362 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 103++(List.range' 761 98++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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
