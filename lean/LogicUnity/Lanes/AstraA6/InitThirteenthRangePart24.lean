import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart23

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_96 : thirteenthRunCert 96 := by
  let T := thirteenthRunTerm 96
  let S := thirteenthRunTerm 97
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 47++List.range' 261 47),47)
  have A : fromEnd T.1 (T.2+2)=306 := by decide +kernel
  have E : P.getD (306-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 47) = some (List.range' 133 47) := by
    exact apEntry_old_run T.1 T.2 133 47 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 261 827 42
      ([]) ((List.range' 303 5++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) (List.range' 261 47) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 303 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 303 877 2
      (List.range' 261 42) ((List.range' 305 3++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 47++List.range' 827 42)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 305 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 305 883 1
      (List.range' 261 44) ((List.range' 306 2++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 47++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 306 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 306 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+306-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 47++(List.range' 261 42++(List.range' 303 2++(List.range' 305 1++List.range' 306 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 47++(List.range' 827 42++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_97 : thirteenthRunCert 97 := by
  let T := thirteenthRunTerm 97
  let S := thirteenthRunTerm 98
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 33++List.range' 133 47))),47)
  have A : fromEnd T.1 (T.2+2)=178 := by decide +kernel
  have E : P.getD (178-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 33) = some (List.range' 16 33) := by
    exact apEntry_old_run T.1 T.2 16 33 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 133 827 42
      ([]) ((List.range' 175 5++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) (List.range' 133 47) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 175 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 175 877 2
      (List.range' 133 42) ((List.range' 177 3++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 47++List.range' 827 42)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 177 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 177 883 1
      (List.range' 133 44) ((List.range' 178 2++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 47++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 178 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 178 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+178-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 33++(List.range' 133 42++(List.range' 175 2++(List.range' 177 1++List.range' 178 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 33++(List.range' 827 42++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (optMap_append_some (apEntry T.1 T.2) slice5 (slice6))))))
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


theorem thirteenth_run_cert_98 : thirteenthRunCert 98 := by
  let T := thirteenthRunTerm 98
  let S := thirteenthRunTerm 99
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 34 5++List.range' 44 5),5)
  have A : fromEnd T.1 (T.2+2)=47 := by decide +kernel
  have E : P.getD (47-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 34 5) = some (List.range' 859 5) := by
    exact apEntry_lookup_run T.1 T.2 34 859 5
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 18))) ((List.range' 39 10++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 33++List.range' 827 32)))) ((List.range' 864 5++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 44 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 44 877 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 28))) ((List.range' 46 3++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 33++List.range' 827 42)))) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 46 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 46 883 1
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 30))) ((List.range' 47 2++(List.range' 827 42++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 33++(List.range' 827 42++List.range' 877 2))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 47 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 47 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+47-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 34 5++(List.range' 44 2++(List.range' 46 1++List.range' 47 2))) := by decide +kernel
  have sx : S.1=(List.range' 859 5++(List.range' 877 2++(List.range' 883 1++List.range' 884 2))) := by decide +kernel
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


theorem thirteenth_run_cert_99 : thirteenthRunCert 99 := by
  let T := thirteenthRunTerm 99
  let S := thirteenthRunTerm 100
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 103++List.range' 761 103),103)
  have A : fromEnd T.1 (T.2+2)=862 := by decide +kernel
  have E : P.getD (862-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 103) = some (List.range' 639 103) := by
    exact apEntry_old_run T.1 T.2 639 103 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 98) = some (List.range' 761 98) := by
    exact apEntry_old_run T.1 T.2 761 98 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 859 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 859 877 2
      ([]) ((List.range' 861 3++(List.range' 877 2++List.range' 883 3))) (List.range' 859 5) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 861 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 861 883 1
      (List.range' 859 2) ((List.range' 862 2++(List.range' 877 2++List.range' 883 3))) ((List.range' 859 5++List.range' 877 2)) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 862 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 862 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+862-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 103++(List.range' 761 98++(List.range' 859 2++(List.range' 861 1++List.range' 862 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 103++(List.range' 761 98++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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
