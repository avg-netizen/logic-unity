import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart15

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_64 : thirteenthRunCert 64 := by
  let T := thirteenthRunTerm 64
  let S := thirteenthRunTerm 65
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 14++List.range' 639 14),14)
  have A : fromEnd T.1 (T.2+2)=651 := by decide +kernel
  have E : P.getD (651-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 14) = some (List.range' 515 14) := by
    exact apEntry_old_run T.1 T.2 515 14 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 8) = some (List.range' 827 8) := by
    exact apEntry_lookup_run T.1 T.2 639 827 8
      ([]) ((List.range' 647 6++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) (List.range' 639 14) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 647 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 647 877 2
      (List.range' 639 8) ((List.range' 649 4++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 14++List.range' 827 8)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 649 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 649 882 2
      (List.range' 639 10) ((List.range' 651 2++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 14++(List.range' 827 8++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 651 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 651 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+651-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 14++(List.range' 639 8++(List.range' 647 2++(List.range' 649 2++List.range' 651 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 14++(List.range' 827 8++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_65 : thirteenthRunCert 65 := by
  let T := thirteenthRunTerm 65
  let S := thirteenthRunTerm 66
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 14++List.range' 515 14),14)
  have A : fromEnd T.1 (T.2+2)=527 := by decide +kernel
  have E : P.getD (527-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 14) = some (List.range' 389 14) := by
    exact apEntry_old_run T.1 T.2 389 14 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 8) = some (List.range' 827 8) := by
    exact apEntry_lookup_run T.1 T.2 515 827 8
      ([]) ((List.range' 523 6++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) (List.range' 515 14) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 523 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 523 877 2
      (List.range' 515 8) ((List.range' 525 4++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) ((List.range' 515 14++List.range' 827 8)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 525 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 525 882 2
      (List.range' 515 10) ((List.range' 527 2++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) ((List.range' 515 14++(List.range' 827 8++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 527 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 527 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+527-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 14++(List.range' 515 8++(List.range' 523 2++(List.range' 525 2++List.range' 527 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 14++(List.range' 827 8++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_66 : thirteenthRunCert 66 := by
  let T := thirteenthRunTerm 66
  let S := thirteenthRunTerm 67
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 14++List.range' 389 14),14)
  have A : fromEnd T.1 (T.2+2)=401 := by decide +kernel
  have E : P.getD (401-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 14) = some (List.range' 261 14) := by
    exact apEntry_old_run T.1 T.2 261 14 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 8) = some (List.range' 827 8) := by
    exact apEntry_lookup_run T.1 T.2 389 827 8
      ([]) ((List.range' 397 6++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) (List.range' 389 14) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 397 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 397 877 2
      (List.range' 389 8) ((List.range' 399 4++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 14++List.range' 827 8)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 399 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 399 882 2
      (List.range' 389 10) ((List.range' 401 2++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 14++(List.range' 827 8++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 401 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 401 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+401-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 14++(List.range' 389 8++(List.range' 397 2++(List.range' 399 2++List.range' 401 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 14++(List.range' 827 8++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_67 : thirteenthRunCert 67 := by
  let T := thirteenthRunTerm 67
  let S := thirteenthRunTerm 68
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 14++List.range' 261 14),14)
  have A : fromEnd T.1 (T.2+2)=273 := by decide +kernel
  have E : P.getD (273-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 14) = some (List.range' 133 14) := by
    exact apEntry_old_run T.1 T.2 133 14 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 8) = some (List.range' 827 8) := by
    exact apEntry_lookup_run T.1 T.2 261 827 8
      ([]) ((List.range' 269 6++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) (List.range' 261 14) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 269 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 269 877 2
      (List.range' 261 8) ((List.range' 271 4++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 14++List.range' 827 8)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 271 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 271 882 2
      (List.range' 261 10) ((List.range' 273 2++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 14++(List.range' 827 8++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 273 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 273 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+273-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 14++(List.range' 261 8++(List.range' 269 2++(List.range' 271 2++List.range' 273 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 14++(List.range' 827 8++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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
