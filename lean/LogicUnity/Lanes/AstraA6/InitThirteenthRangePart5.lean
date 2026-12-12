import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart4

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_20 : thirteenthRunCert 20 := by
  let T := thirteenthRunTerm 20
  let S := thirteenthRunTerm 21
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 34++(List.range' 68 2++List.range' 71 46)))),48)
  have A : fromEnd T.1 (T.2+2)=115 := by decide +kernel
  have E : P.getD (115-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 761 4) := by
    exact apEntry_lookup_run T.1 T.2 0 761 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 46++(List.range' 761 108++(List.range' 877 2++List.range' 882 4)))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 46)))) ((List.range' 765 104++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 765 10) := by
    exact apEntry_lookup_run T.1 T.2 5 765 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 46++(List.range' 761 108++(List.range' 877 2++List.range' 882 4))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 46++List.range' 761 4))))) ((List.range' 775 94++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 34) = some (List.range' 775 34) := by
    exact apEntry_lookup_run T.1 T.2 16 775 34
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 50 20++(List.range' 71 46++(List.range' 761 108++(List.range' 877 2++List.range' 882 4))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 46++List.range' 761 14))))) ((List.range' 809 60++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 827 2) := by
    exact apEntry_lookup_run T.1 T.2 68 827 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 46++(List.range' 761 108++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 46++List.range' 761 66))))) ((List.range' 829 40++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 40) = some (List.range' 829 40) := by
    exact apEntry_lookup_run T.1 T.2 71 829 40
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 111 6++(List.range' 761 108++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 46++List.range' 761 68))))) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 111 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 111 877 2
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 40)))) ((List.range' 113 4++(List.range' 761 108++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 46++List.range' 761 108))))) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 113 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 113 882 2
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 42)))) ((List.range' 115 2++(List.range' 761 108++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 46++(List.range' 761 108++List.range' 877 2)))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 115 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 115 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+115-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 34++(List.range' 68 2++(List.range' 71 40++(List.range' 111 2++(List.range' 113 2++List.range' 115 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 761 4++(List.range' 765 10++(List.range' 775 34++(List.range' 827 2++(List.range' 829 40++(List.range' 877 2++(List.range' 882 2++List.range' 884 2))))))) := by decide +kernel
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


theorem thirteenth_run_cert_21 : thirteenthRunCert 21 := by
  let T := thirteenthRunTerm 21
  let S := thirteenthRunTerm 22
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 48++List.range' 761 48),48)
  have A : fromEnd T.1 (T.2+2)=807 := by decide +kernel
  have E : P.getD (807-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 48) = some (List.range' 639 48) := by
    exact apEntry_old_run T.1 T.2 639 48 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 761 827 42
      ([]) ((List.range' 803 6++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) (List.range' 761 48) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 803 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 803 877 2
      (List.range' 761 42) ((List.range' 805 4++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 761 48++List.range' 827 42)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 805 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 805 882 2
      (List.range' 761 44) ((List.range' 807 2++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 761 48++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 807 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 807 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+807-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 48++(List.range' 761 42++(List.range' 803 2++(List.range' 805 2++List.range' 807 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 48++(List.range' 827 42++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_22 : thirteenthRunCert 22 := by
  let T := thirteenthRunTerm 22
  let S := thirteenthRunTerm 23
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 48++List.range' 639 48),48)
  have A : fromEnd T.1 (T.2+2)=685 := by decide +kernel
  have E : P.getD (685-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 48) = some (List.range' 515 48) := by
    exact apEntry_old_run T.1 T.2 515 48 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 639 827 42
      ([]) ((List.range' 681 6++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) (List.range' 639 48) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 681 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 681 877 2
      (List.range' 639 42) ((List.range' 683 4++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 48++List.range' 827 42)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 683 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 683 882 2
      (List.range' 639 44) ((List.range' 685 2++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 48++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 685 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 685 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+685-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 48++(List.range' 639 42++(List.range' 681 2++(List.range' 683 2++List.range' 685 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 48++(List.range' 827 42++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_23 : thirteenthRunCert 23 := by
  let T := thirteenthRunTerm 23
  let S := thirteenthRunTerm 24
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 48++List.range' 515 48),48)
  have A : fromEnd T.1 (T.2+2)=561 := by decide +kernel
  have E : P.getD (561-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 48) = some (List.range' 389 48) := by
    exact apEntry_old_run T.1 T.2 389 48 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 515 827 42
      ([]) ((List.range' 557 6++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) (List.range' 515 48) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 557 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 557 877 2
      (List.range' 515 42) ((List.range' 559 4++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 515 48++List.range' 827 42)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 559 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 559 882 2
      (List.range' 515 44) ((List.range' 561 2++(List.range' 827 42++(List.range' 877 2++List.range' 882 4)))) ((List.range' 515 48++(List.range' 827 42++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 561 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 561 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+561-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 48++(List.range' 515 42++(List.range' 557 2++(List.range' 559 2++List.range' 561 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 48++(List.range' 827 42++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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
