import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart35

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_144 : thirteenthRunCert 144 := by
  let T := thirteenthRunTerm 144
  let S := thirteenthRunTerm 145
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 74++List.range' 389 74),74)
  have A : fromEnd T.1 (T.2+2)=461 := by decide +kernel
  have E : P.getD (461-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 74) = some (List.range' 261 74) := by
    exact apEntry_old_run T.1 T.2 261 74 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 69) = some (List.range' 761 69) := by
    exact apEntry_lookup_run T.1 T.2 389 761 69
      ([]) ((List.range' 458 5++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) (List.range' 389 74) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 458 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 458 877 2
      (List.range' 389 69) ((List.range' 460 3++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 74++List.range' 761 69)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 460 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 460 883 1
      (List.range' 389 71) ((List.range' 461 2++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 74++(List.range' 761 69++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 461 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 461 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+461-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 74++(List.range' 389 69++(List.range' 458 2++(List.range' 460 1++List.range' 461 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 74++(List.range' 761 69++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_145 : thirteenthRunCert 145 := by
  let T := thirteenthRunTerm 145
  let S := thirteenthRunTerm 146
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 74++List.range' 261 74),74)
  have A : fromEnd T.1 (T.2+2)=333 := by decide +kernel
  have E : P.getD (333-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 74) = some (List.range' 133 74) := by
    exact apEntry_old_run T.1 T.2 133 74 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 69) = some (List.range' 761 69) := by
    exact apEntry_lookup_run T.1 T.2 261 761 69
      ([]) ((List.range' 330 5++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) (List.range' 261 74) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 330 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 330 877 2
      (List.range' 261 69) ((List.range' 332 3++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 74++List.range' 761 69)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 332 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 332 883 1
      (List.range' 261 71) ((List.range' 333 2++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 74++(List.range' 761 69++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 333 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 333 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+333-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 74++(List.range' 261 69++(List.range' 330 2++(List.range' 332 1++List.range' 333 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 74++(List.range' 761 69++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_146 : thirteenthRunCert 146 := by
  let T := thirteenthRunTerm 146
  let S := thirteenthRunTerm 147
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++List.range' 133 74)))),74)
  have A : fromEnd T.1 (T.2+2)=205 := by decide +kernel
  have E : P.getD (205-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 6) = some (List.range' 71 6) := by
    exact apEntry_old_run T.1 T.2 71 6 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 69) = some (List.range' 761 69) := by
    exact apEntry_lookup_run T.1 T.2 133 761 69
      ([]) ((List.range' 202 5++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) (List.range' 133 74) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 202 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 202 877 2
      (List.range' 133 69) ((List.range' 204 3++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 74++List.range' 761 69)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 204 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 204 883 1
      (List.range' 133 71) ((List.range' 205 2++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 74++(List.range' 761 69++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 205 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 205 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+205-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++(List.range' 133 69++(List.range' 202 2++(List.range' 204 1++List.range' 205 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++(List.range' 761 69++(List.range' 877 2++(List.range' 883 1++List.range' 884 2))))))) := by decide +kernel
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


theorem thirteenth_run_cert_147 : thirteenthRunCert 147 := by
  let T := thirteenthRunTerm 147
  let S := thirteenthRunTerm 148
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 4++(List.range' 68 2++List.range' 71 6))),8)
  have A : fromEnd T.1 (T.2+2)=75 := by decide +kernel
  have E : P.getD (75-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 761 4) := by
    exact apEntry_lookup_run T.1 T.2 0 761 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 6++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 6)))) ((List.range' 765 65++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 4) = some (List.range' 765 4) := by
    exact apEntry_lookup_run T.1 T.2 5 765 4
      (List.range' 0 4) ((List.range' 9 6++(List.range' 16 54++(List.range' 71 6++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++List.range' 761 4))))) ((List.range' 769 61++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 827 2) := by
    exact apEntry_lookup_run T.1 T.2 68 827 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 6++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++List.range' 761 66))))) (([829]++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 1) = some (List.range' 829 1) := by
    exact apEntry_lookup_run T.1 T.2 71 829 1
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 72 5++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++List.range' 761 68))))) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 72 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 72 877 2
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++[71])))) ((List.range' 74 3++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++List.range' 761 69))))) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 74 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 74 883 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 3)))) ((List.range' 75 2++(List.range' 761 69++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++(List.range' 761 69++List.range' 877 2)))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 75 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 75 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+75-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 4++(List.range' 68 2++(List.range' 71 1++(List.range' 72 2++(List.range' 74 1++List.range' 75 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 761 4++(List.range' 765 4++(List.range' 827 2++(List.range' 829 1++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))))) := by decide +kernel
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

end LogicUnity.Lanes.AstraA6
