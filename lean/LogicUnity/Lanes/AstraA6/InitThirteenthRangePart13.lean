import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart12

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_52 : thirteenthRunCert 52 := by
  let T := thirteenthRunTerm 52
  let S := thirteenthRunTerm 53
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 26++List.range' 389 26),26)
  have A : fromEnd T.1 (T.2+2)=413 := by decide +kernel
  have E : P.getD (413-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 26) = some (List.range' 261 26) := by
    exact apEntry_old_run T.1 T.2 261 26 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 389 827 20
      ([]) ((List.range' 409 6++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) (List.range' 389 26) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 409 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 409 877 2
      (List.range' 389 20) ((List.range' 411 4++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 26++List.range' 827 20)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 411 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 411 882 2
      (List.range' 389 22) ((List.range' 413 2++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 26++(List.range' 827 20++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 413 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 413 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+413-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 26++(List.range' 389 20++(List.range' 409 2++(List.range' 411 2++List.range' 413 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 26++(List.range' 827 20++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_53 : thirteenthRunCert 53 := by
  let T := thirteenthRunTerm 53
  let S := thirteenthRunTerm 54
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 26++List.range' 261 26),26)
  have A : fromEnd T.1 (T.2+2)=285 := by decide +kernel
  have E : P.getD (285-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 26) = some (List.range' 133 26) := by
    exact apEntry_old_run T.1 T.2 133 26 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 261 827 20
      ([]) ((List.range' 281 6++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) (List.range' 261 26) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 281 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 281 877 2
      (List.range' 261 20) ((List.range' 283 4++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 26++List.range' 827 20)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 283 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 283 882 2
      (List.range' 261 22) ((List.range' 285 2++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 26++(List.range' 827 20++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 285 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 285 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+285-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 26++(List.range' 261 20++(List.range' 281 2++(List.range' 283 2++List.range' 285 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 26++(List.range' 827 20++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_54 : thirteenthRunCert 54 := by
  let T := thirteenthRunTerm 54
  let S := thirteenthRunTerm 55
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 12++List.range' 133 26))),26)
  have A : fromEnd T.1 (T.2+2)=157 := by decide +kernel
  have E : P.getD (157-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 12) = some (List.range' 16 12) := by
    exact apEntry_old_run T.1 T.2 16 12 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 133 827 20
      ([]) ((List.range' 153 6++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) (List.range' 133 26) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 153 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 153 877 2
      (List.range' 133 20) ((List.range' 155 4++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) ((List.range' 133 26++List.range' 827 20)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 155 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 155 882 2
      (List.range' 133 22) ((List.range' 157 2++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) ((List.range' 133 26++(List.range' 827 20++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 157 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 157 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+157-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 12++(List.range' 133 20++(List.range' 153 2++(List.range' 155 2++List.range' 157 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 12++(List.range' 827 20++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))))) := by decide +kernel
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


theorem thirteenth_run_cert_55 : thirteenthRunCert 55 := by
  let T := thirteenthRunTerm 55
  let S := thirteenthRunTerm 56
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 9 6++List.range' 22 6),6)
  have A : fromEnd T.1 (T.2+2)=26 := by decide +kernel
  have E : P.getD (26-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 9 6) = some (List.range' 835 6) := by
    exact apEntry_lookup_run T.1 T.2 9 835 6
      ((List.range' 0 4++List.range' 5 4)) ((List.range' 16 12++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 12++List.range' 827 8)))) ((List.range' 841 6++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 22 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 22 877 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 6))) ((List.range' 24 4++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 12++List.range' 827 20)))) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 24 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 24 882 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 8))) ((List.range' 26 2++(List.range' 827 20++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 12++(List.range' 827 20++List.range' 877 2))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 26 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 26 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+26-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 9 6++(List.range' 22 2++(List.range' 24 2++List.range' 26 2))) := by decide +kernel
  have sx : S.1=(List.range' 835 6++(List.range' 877 2++(List.range' 882 2++List.range' 884 2))) := by decide +kernel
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
