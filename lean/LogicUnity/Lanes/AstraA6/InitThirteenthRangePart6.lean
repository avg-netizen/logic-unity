import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart5

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_24 : thirteenthRunCert 24 := by
  let T := thirteenthRunTerm 24
  let S := thirteenthRunTerm 25
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 48++List.range' 389 48),48)
  have A : fromEnd T.1 (T.2+2)=435 := by decide +kernel
  have E : P.getD (435-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 48) = some (List.range' 261 48) := by
    exact apEntry_old_run T.1 T.2 261 48 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 389 827 42
      ([]) ((List.range' 431 6++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) (List.range' 389 48) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 431 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 431 877 2
      (List.range' 389 42) ((List.range' 433 4++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 48++List.range' 827 42)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 433 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 433 882 2
      (List.range' 389 44) ((List.range' 435 2++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 48++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 435 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 435 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+435-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 48++(List.range' 389 42++(List.range' 431 2++(List.range' 433 2++List.range' 435 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 48++(List.range' 827 42++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_25 : thirteenthRunCert 25 := by
  let T := thirteenthRunTerm 25
  let S := thirteenthRunTerm 26
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 48++List.range' 261 48),48)
  have A : fromEnd T.1 (T.2+2)=307 := by decide +kernel
  have E : P.getD (307-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 48) = some (List.range' 133 48) := by
    exact apEntry_old_run T.1 T.2 133 48 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 261 827 42
      ([]) ((List.range' 303 6++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) (List.range' 261 48) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 303 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 303 877 2
      (List.range' 261 42) ((List.range' 305 4++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 48++List.range' 827 42)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 305 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 305 882 2
      (List.range' 261 44) ((List.range' 307 2++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 48++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 307 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 307 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+307-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 48++(List.range' 261 42++(List.range' 303 2++(List.range' 305 2++List.range' 307 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 48++(List.range' 827 42++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_26 : thirteenthRunCert 26 := by
  let T := thirteenthRunTerm 26
  let S := thirteenthRunTerm 27
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 34++List.range' 133 48))),48)
  have A : fromEnd T.1 (T.2+2)=179 := by decide +kernel
  have E : P.getD (179-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 34) = some (List.range' 16 34) := by
    exact apEntry_old_run T.1 T.2 16 34 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 133 827 42
      ([]) ((List.range' 175 6++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) (List.range' 133 48) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 175 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 175 877 2
      (List.range' 133 42) ((List.range' 177 4++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 133 48++List.range' 827 42)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 177 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 177 882 2
      (List.range' 133 44) ((List.range' 179 2++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 133 48++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 179 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 179 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+179-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 34++(List.range' 133 42++(List.range' 175 2++(List.range' 177 2++List.range' 179 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 34++(List.range' 827 42++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))))) := by decide +kernel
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


theorem thirteenth_run_cert_27 : thirteenthRunCert 27 := by
  let T := thirteenthRunTerm 27
  let S := thirteenthRunTerm 28
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 34 6++List.range' 44 6),6)
  have A : fromEnd T.1 (T.2+2)=48 := by decide +kernel
  have E : P.getD (48-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 34 6) = some (List.range' 859 6) := by
    exact apEntry_lookup_run T.1 T.2 34 859 6
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 18))) ((List.range' 40 10++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 34++List.range' 827 32)))) ((List.range' 865 4++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 44 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 44 877 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 28))) ((List.range' 46 4++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 34++List.range' 827 42)))) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 46 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 46 882 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 30))) ((List.range' 48 2++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 34++(List.range' 827 42++List.range' 877 2))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 48 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 48 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+48-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 34 6++(List.range' 44 2++(List.range' 46 2++List.range' 48 2))) := by decide +kernel
  have sx : S.1=(List.range' 859 6++(List.range' 877 2++(List.range' 882 2++List.range' 884 2))) := by decide +kernel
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

end LogicUnity.Lanes.AstraA6
