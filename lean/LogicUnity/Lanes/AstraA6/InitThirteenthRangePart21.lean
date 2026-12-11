import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart20

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_84 : thirteenthRunCert 84 := by
  let T := thirteenthRunTerm 84
  let S := thirteenthRunTerm 85
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 44 5++List.range' 52 5),5)
  have A : fromEnd T.1 (T.2+2)=55 := by decide +kernel
  have E : P.getD (55-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 44 5) = some (List.range' 869 5) := by
    exact apEntry_lookup_run T.1 T.2 44 869 5
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 28))) ((List.range' 49 8++(List.range' 827 52++List.range' 883 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 41++List.range' 827 42)))) ((List.range' 874 5++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 52 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 52 877 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 36))) ((List.range' 54 3++(List.range' 827 52++List.range' 883 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 41++List.range' 827 50)))) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 54 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 54 883 1
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 38))) ((List.range' 55 2++(List.range' 827 52++List.range' 883 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 41++List.range' 827 52)))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 55 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 55 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+55-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 44 5++(List.range' 52 2++(List.range' 54 1++List.range' 55 2))) := by decide +kernel
  have sx : S.1=(List.range' 869 5++(List.range' 877 2++(List.range' 883 1++List.range' 884 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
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


theorem thirteenth_run_cert_85 : thirteenthRunCert 85 := by
  let T := thirteenthRunTerm 85
  let S := thirteenthRunTerm 86
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 113++List.range' 761 113),113)
  have A : fromEnd T.1 (T.2+2)=872 := by decide +kernel
  have E : P.getD (872-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 113) = some (List.range' 639 113) := by
    exact apEntry_old_run T.1 T.2 639 113 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 108) = some (List.range' 761 108) := by
    exact apEntry_old_run T.1 T.2 761 108 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 869 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 869 877 2
      ([]) ((List.range' 871 3++(List.range' 877 2++List.range' 883 3))) (List.range' 869 5) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 871 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 871 883 1
      (List.range' 869 2) ((List.range' 872 2++(List.range' 877 2++List.range' 883 3))) ((List.range' 869 5++List.range' 877 2)) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 872 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 872 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+872-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 113++(List.range' 761 108++(List.range' 869 2++(List.range' 871 1++List.range' 872 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 113++(List.range' 761 108++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_86 : thirteenthRunCert 86 := by
  let T := thirteenthRunTerm 86
  let S := thirteenthRunTerm 87
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 113++List.range' 639 113),113)
  have A : fromEnd T.1 (T.2+2)=750 := by decide +kernel
  have E : P.getD (750-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 113) = some (List.range' 515 113) := by
    exact apEntry_old_run T.1 T.2 515 113 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 108) = some (List.range' 761 108) := by
    exact apEntry_lookup_run T.1 T.2 639 761 108
      ([]) ((List.range' 747 5++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) (List.range' 639 113) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 747 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 747 877 2
      (List.range' 639 108) ((List.range' 749 3++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 113++List.range' 761 108)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 749 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 749 883 1
      (List.range' 639 110) ((List.range' 750 2++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 113++(List.range' 761 108++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 750 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 750 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+750-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 113++(List.range' 639 108++(List.range' 747 2++(List.range' 749 1++List.range' 750 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 113++(List.range' 761 108++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_87 : thirteenthRunCert 87 := by
  let T := thirteenthRunTerm 87
  let S := thirteenthRunTerm 88
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 113++List.range' 515 113),113)
  have A : fromEnd T.1 (T.2+2)=626 := by decide +kernel
  have E : P.getD (626-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 113) = some (List.range' 389 113) := by
    exact apEntry_old_run T.1 T.2 389 113 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 108) = some (List.range' 761 108) := by
    exact apEntry_lookup_run T.1 T.2 515 761 108
      ([]) ((List.range' 623 5++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) (List.range' 515 113) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 623 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 623 877 2
      (List.range' 515 108) ((List.range' 625 3++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 113++List.range' 761 108)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 625 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 625 883 1
      (List.range' 515 110) ((List.range' 626 2++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 113++(List.range' 761 108++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 626 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 626 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+626-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 113++(List.range' 515 108++(List.range' 623 2++(List.range' 625 1++List.range' 626 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 113++(List.range' 761 108++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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
