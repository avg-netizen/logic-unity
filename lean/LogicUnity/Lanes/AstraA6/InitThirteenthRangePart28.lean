import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart27

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_112 : thirteenthRunCert 112 := by
  let T := thirteenthRunTerm 112
  let S := thirteenthRunTerm 113
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 22 5++List.range' 34 5),5)
  have A : fromEnd T.1 (T.2+2)=37 := by decide +kernel
  have E : P.getD (37-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 22 5) = some (List.range' 847 5) := by
    exact apEntry_lookup_run T.1 T.2 22 847 5
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 6))) ((List.range' 27 12++(List.range' 827 32++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 23++List.range' 827 20)))) ((List.range' 852 7++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 34 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 34 877 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 18))) ((List.range' 36 3++(List.range' 827 32++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 23++List.range' 827 32)))) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 36 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 36 883 1
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 20))) ((List.range' 37 2++(List.range' 827 32++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 23++(List.range' 827 32++List.range' 877 2))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 37 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 37 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+37-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 22 5++(List.range' 34 2++(List.range' 36 1++List.range' 37 2))) := by decide +kernel
  have sx : S.1=(List.range' 847 5++(List.range' 877 2++(List.range' 883 1++List.range' 884 2))) := by decide +kernel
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


theorem thirteenth_run_cert_113 : thirteenthRunCert 113 := by
  let T := thirteenthRunTerm 113
  let S := thirteenthRunTerm 114
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 91++List.range' 761 91),91)
  have A : fromEnd T.1 (T.2+2)=850 := by decide +kernel
  have E : P.getD (850-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 91) = some (List.range' 639 91) := by
    exact apEntry_old_run T.1 T.2 639 91 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 86) = some (List.range' 761 86) := by
    exact apEntry_old_run T.1 T.2 761 86 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 847 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 847 877 2
      ([]) ((List.range' 849 3++(List.range' 877 2++List.range' 883 3))) (List.range' 847 5) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 849 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 849 883 1
      (List.range' 847 2) ((List.range' 850 2++(List.range' 877 2++List.range' 883 3))) ((List.range' 847 5++List.range' 877 2)) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 850 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 850 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+850-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 91++(List.range' 761 86++(List.range' 847 2++(List.range' 849 1++List.range' 850 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 91++(List.range' 761 86++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_114 : thirteenthRunCert 114 := by
  let T := thirteenthRunTerm 114
  let S := thirteenthRunTerm 115
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 91++List.range' 639 91),91)
  have A : fromEnd T.1 (T.2+2)=728 := by decide +kernel
  have E : P.getD (728-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 91) = some (List.range' 515 91) := by
    exact apEntry_old_run T.1 T.2 515 91 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 639 761 86
      ([]) ((List.range' 725 5++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) (List.range' 639 91) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 725 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 725 877 2
      (List.range' 639 86) ((List.range' 727 3++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 91++List.range' 761 86)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 727 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 727 883 1
      (List.range' 639 88) ((List.range' 728 2++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 91++(List.range' 761 86++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 728 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 728 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+728-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 91++(List.range' 639 86++(List.range' 725 2++(List.range' 727 1++List.range' 728 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 91++(List.range' 761 86++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_115 : thirteenthRunCert 115 := by
  let T := thirteenthRunTerm 115
  let S := thirteenthRunTerm 116
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 91++List.range' 515 91),91)
  have A : fromEnd T.1 (T.2+2)=604 := by decide +kernel
  have E : P.getD (604-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 91) = some (List.range' 389 91) := by
    exact apEntry_old_run T.1 T.2 389 91 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 515 761 86
      ([]) ((List.range' 601 5++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) (List.range' 515 91) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 601 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 601 877 2
      (List.range' 515 86) ((List.range' 603 3++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 91++List.range' 761 86)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 603 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 603 883 1
      (List.range' 515 88) ((List.range' 604 2++(List.range' 761 86++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 91++(List.range' 761 86++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 604 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 604 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+604-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 91++(List.range' 515 86++(List.range' 601 2++(List.range' 603 1++List.range' 604 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 91++(List.range' 761 86++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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
