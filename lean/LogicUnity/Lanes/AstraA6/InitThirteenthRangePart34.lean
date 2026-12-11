import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart33

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_136 : thirteenthRunCert 136 := by
  let T := thirteenthRunTerm 136
  let S := thirteenthRunTerm 137
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 13++List.range' 515 13),13)
  have A : fromEnd T.1 (T.2+2)=526 := by decide +kernel
  have E : P.getD (526-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 13) = some (List.range' 389 13) := by
    exact apEntry_old_run T.1 T.2 389 13 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 8) = some (List.range' 827 8) := by
    exact apEntry_lookup_run T.1 T.2 515 827 8
      ([]) ((List.range' 523 5++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) (List.range' 515 13) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 523 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 523 877 2
      (List.range' 515 8) ((List.range' 525 3++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 13++List.range' 827 8)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 525 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 525 883 1
      (List.range' 515 10) ((List.range' 526 2++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 13++(List.range' 827 8++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 526 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 526 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+526-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 13++(List.range' 515 8++(List.range' 523 2++(List.range' 525 1++List.range' 526 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 13++(List.range' 827 8++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_137 : thirteenthRunCert 137 := by
  let T := thirteenthRunTerm 137
  let S := thirteenthRunTerm 138
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 13++List.range' 389 13),13)
  have A : fromEnd T.1 (T.2+2)=400 := by decide +kernel
  have E : P.getD (400-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 13) = some (List.range' 261 13) := by
    exact apEntry_old_run T.1 T.2 261 13 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 8) = some (List.range' 827 8) := by
    exact apEntry_lookup_run T.1 T.2 389 827 8
      ([]) ((List.range' 397 5++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) (List.range' 389 13) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 397 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 397 877 2
      (List.range' 389 8) ((List.range' 399 3++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 13++List.range' 827 8)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 399 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 399 883 1
      (List.range' 389 10) ((List.range' 400 2++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 13++(List.range' 827 8++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 400 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 400 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+400-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 13++(List.range' 389 8++(List.range' 397 2++(List.range' 399 1++List.range' 400 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 13++(List.range' 827 8++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_138 : thirteenthRunCert 138 := by
  let T := thirteenthRunTerm 138
  let S := thirteenthRunTerm 139
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 13++List.range' 261 13),13)
  have A : fromEnd T.1 (T.2+2)=272 := by decide +kernel
  have E : P.getD (272-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 13) = some (List.range' 133 13) := by
    exact apEntry_old_run T.1 T.2 133 13 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 8) = some (List.range' 827 8) := by
    exact apEntry_lookup_run T.1 T.2 261 827 8
      ([]) ((List.range' 269 5++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) (List.range' 261 13) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 269 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 269 877 2
      (List.range' 261 8) ((List.range' 271 3++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 13++List.range' 827 8)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 271 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 271 883 1
      (List.range' 261 10) ((List.range' 272 2++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 13++(List.range' 827 8++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 272 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 272 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+272-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 13++(List.range' 261 8++(List.range' 269 2++(List.range' 271 1++List.range' 272 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 13++(List.range' 827 8++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_139 : thirteenthRunCert 139 := by
  let T := thirteenthRunTerm 139
  let S := thirteenthRunTerm 140
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 9++List.range' 133 13)),13)
  have A : fromEnd T.1 (T.2+2)=144 := by decide +kernel
  have E : P.getD (144-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 9) = some (List.range' 5 9) := by
    exact apEntry_old_run T.1 T.2 5 9 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 133 8) = some (List.range' 827 8) := by
    exact apEntry_lookup_run T.1 T.2 133 827 8
      ([]) ((List.range' 141 5++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) (List.range' 133 13) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 141 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 141 877 2
      (List.range' 133 8) ((List.range' 143 3++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 13++List.range' 827 8)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 143 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 143 883 1
      (List.range' 133 10) ((List.range' 144 2++(List.range' 827 8++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 13++(List.range' 827 8++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 144 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 144 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+144-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 9++(List.range' 133 8++(List.range' 141 2++(List.range' 143 1++List.range' 144 2))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 9++(List.range' 827 8++(List.range' 877 2++(List.range' 883 1++List.range' 884 2))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (slice5)))))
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
