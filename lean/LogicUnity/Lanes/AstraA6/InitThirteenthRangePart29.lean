import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart28

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_116 : thirteenthRunCert 116 := by
  let T := thirteenthRunTerm 116
  let S := thirteenthRunTerm 117
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 91++List.range' 389 91),91)
  have A : fromEnd T.1 (T.2+2)=478 := by decide +kernel
  have E : P.getD (478-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 91) = some (List.range' 261 91) := by
    exact apEntry_old_run T.1 T.2 261 91 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 389 761 86
      ([]) ((List.range' 475 5++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) (List.range' 389 91) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 475 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 475 877 2
      (List.range' 389 86) ((List.range' 477 3++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 91++List.range' 761 86)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 477 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 477 883 1
      (List.range' 389 88) ((List.range' 478 2++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 91++(List.range' 761 86++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 478 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 478 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+478-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 91++(List.range' 389 86++(List.range' 475 2++(List.range' 477 1++List.range' 478 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 91++(List.range' 761 86++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_117 : thirteenthRunCert 117 := by
  let T := thirteenthRunTerm 117
  let S := thirteenthRunTerm 118
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 91++List.range' 261 91),91)
  have A : fromEnd T.1 (T.2+2)=350 := by decide +kernel
  have E : P.getD (350-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 91) = some (List.range' 133 91) := by
    exact apEntry_old_run T.1 T.2 133 91 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 261 761 86
      ([]) ((List.range' 347 5++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) (List.range' 261 91) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 347 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 347 877 2
      (List.range' 261 86) ((List.range' 349 3++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 91++List.range' 761 86)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 349 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 349 883 1
      (List.range' 261 88) ((List.range' 350 2++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 91++(List.range' 761 86++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 350 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 350 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+350-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 91++(List.range' 261 86++(List.range' 347 2++(List.range' 349 1++List.range' 350 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 91++(List.range' 761 86++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_118 : thirteenthRunCert 118 := by
  let T := thirteenthRunTerm 118
  let S := thirteenthRunTerm 119
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 133 91)))),91)
  have A : fromEnd T.1 (T.2+2)=222 := by decide +kernel
  have E : P.getD (222-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 23) = some (List.range' 71 23) := by
    exact apEntry_old_run T.1 T.2 71 23 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 133 761 86
      ([]) ((List.range' 219 5++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) (List.range' 133 91) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 219 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 219 877 2
      (List.range' 133 86) ((List.range' 221 3++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 91++List.range' 761 86)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 221 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 221 883 1
      (List.range' 133 88) ((List.range' 222 2++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 91++(List.range' 761 86++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 222 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 222 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+222-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++(List.range' 133 86++(List.range' 219 2++(List.range' 221 1++List.range' 222 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++(List.range' 761 86++(List.range' 877 2++(List.range' 883 1++List.range' 884 2))))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (optMap_append_some (apEntry T.1 T.2) slice5 (optMap_append_some (apEntry T.1 T.2) slice6 (slice7)))))))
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


theorem thirteenth_run_cert_119 : thirteenthRunCert 119 := by
  let T := thirteenthRunTerm 119
  let S := thirteenthRunTerm 120
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 11++(List.range' 68 2++List.range' 71 23)))),25)
  have A : fromEnd T.1 (T.2+2)=92 := by decide +kernel
  have E : P.getD (92-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 761 4) := by
    exact apEntry_lookup_run T.1 T.2 0 761 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 23++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 23)))) ((List.range' 765 82++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 765 10) := by
    exact apEntry_lookup_run T.1 T.2 5 765 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 23++(List.range' 761 86++(List.range' 877 2++List.range' 883 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 761 4))))) ((List.range' 775 72++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 11) = some (List.range' 775 11) := by
    exact apEntry_lookup_run T.1 T.2 16 775 11
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 27 43++(List.range' 71 23++(List.range' 761 86++(List.range' 877 2++List.range' 883 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 761 14))))) ((List.range' 786 61++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 827 2) := by
    exact apEntry_lookup_run T.1 T.2 68 827 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 23++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 761 66))))) ((List.range' 829 18++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 18) = some (List.range' 829 18) := by
    exact apEntry_lookup_run T.1 T.2 71 829 18
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 89 5++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 761 68))))) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 89 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 89 877 2
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 18)))) ((List.range' 91 3++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++List.range' 761 86))))) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 91 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 91 883 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 20)))) ((List.range' 92 2++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 23++(List.range' 761 86++List.range' 877 2)))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 92 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 92 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+92-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 11++(List.range' 68 2++(List.range' 71 18++(List.range' 89 2++(List.range' 91 1++List.range' 92 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 761 4++(List.range' 765 10++(List.range' 775 11++(List.range' 827 2++(List.range' 829 18++(List.range' 877 2++(List.range' 883 1++List.range' 884 2))))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (optMap_append_some (apEntry T.1 T.2) slice5 (optMap_append_some (apEntry T.1 T.2) slice6 (slice7)))))))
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
